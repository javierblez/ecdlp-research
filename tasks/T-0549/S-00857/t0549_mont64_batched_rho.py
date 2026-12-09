#!/usr/bin/env python3
"""
T-0549: 64-bit Montgomery-REDC batched parallel DP Pollard rho engine for 48-64 bit primes.

Pure Python stdlib only, deterministic.
1. Implements exact 64-bit Montgomery REDC arithmetic (R = 2^64, Newton-lifted p_inv)
   and arbitrary-length Montgomery batch inversion supporting all odd primes p < 2^64,
   verified against exact modular arithmetic on I-004 (48b), I-005 (56b), I-006 (64b),
   and p = 2^64 - 59.
2. Implements batched DP negation-map Pollard rho (general Weierstrass curves) and
   batched DP mu_6-quotient Pollard rho (j = 0 curves, with short-cycle escape),
   amortizing 1 modular inversion over M = 64 parallel walkers.
3. Solves I-001 (24b), I-002 (32b, h=4), and deterministic 24-, 28-, and 32-bit
   prime-order j = 0 scale models with 100% [k]P = Q verification, counting every
   EC addition, batch inversion, and REDC multiplication, and benchmarking throughput
   vs a single-walker baseline and on 48-64 bit primes (I-004, I-005, I-006).
"""

import json
import math
import random
import time

MASK64 = (1 << 64) - 1
R64 = 1 << 64


# ---------- Exact 64-bit Montgomery REDC arithmetic ----------

class Mont64:
    """Exact Montgomery arithmetic modulo any odd prime p < 2^64 with R = 2^64."""
    __slots__ = ("p", "p_inv", "r1", "r2", "muls", "invs", "batch_invs")

    def __init__(self, p: int):
        assert 3 <= p < R64 and (p & 1) == 1
        self.p = p
        # Compute p_inv = -p^(-1) mod 2^64 via 6 Newton-Hensel iterations
        inv = 1
        for _ in range(6):
            inv = (inv * (2 - p * inv)) & MASK64
        self.p_inv = (-inv) & MASK64
        assert ((p * self.p_inv) & MASK64) == MASK64
        self.r1 = R64 % p
        self.r2 = (self.r1 * self.r1) % p
        self.muls = 0
        self.invs = 0
        self.batch_invs = 0

    def redc(self, t: int) -> int:
        m = ((t & MASK64) * self.p_inv) & MASK64
        u = (t + m * self.p) >> 64
        return u - self.p if u >= self.p else u

    def to_mont(self, a: int) -> int:
        return self.redc((a % self.p) * self.r2)

    def from_mont(self, a: int) -> int:
        return self.redc(a)

    def mul(self, a: int, b: int) -> int:
        self.muls += 1
        m = (((a * b) & MASK64) * self.p_inv) & MASK64
        u = (a * b + m * self.p) >> 64
        return u - self.p if u >= self.p else u

    def add(self, a: int, b: int) -> int:
        s = a + b
        return s - self.p if s >= self.p else s

    def sub(self, a: int, b: int) -> int:
        s = a - b
        return s + self.p if s < 0 else s

    def batch_inv(self, vals):
        """
        Arbitrary-length Montgomery batch inversion.
        Given list of Montgomery residues vals (any zeros safely return 0),
        returns list of Montgomery inverses using 1 modular inversion + <= 3(M-1) REDC muls.
        """
        n = len(vals)
        if n == 0:
            return []
        p = self.p
        p_inv = self.p_inv
        r1 = self.r1

        prefix = [0] * n
        acc = r1
        for i, v in enumerate(vals):
            prefix[i] = acc
            if v != 0:
                t = acc * v
                m = ((t & MASK64) * p_inv) & MASK64
                u = (t + m * p) >> 64
                acc = u - p if u >= p else u
                self.muls += 1

        # Single modular inversion of accumulated product
        acc_std = self.redc(acc)
        inv_std = pow(acc_std, -1, p)
        inv_acc = self.to_mont(inv_std)
        self.invs += 1
        self.batch_invs += 1

        out = [0] * n
        for i in range(n - 1, -1, -1):
            v = vals[i]
            if v != 0:
                # out[i] = inv_acc * prefix[i]
                t1 = inv_acc * prefix[i]
                m1 = ((t1 & MASK64) * p_inv) & MASK64
                u1 = (t1 + m1 * p) >> 64
                out[i] = u1 - p if u1 >= p else u1
                # inv_acc = inv_acc * v
                t2 = inv_acc * v
                m2 = ((t2 & MASK64) * p_inv) & MASK64
                u2 = (t2 + m2 * p) >> 64
                inv_acc = u2 - p if u2 >= p else u2
                self.muls += 2
        return out


# ---------- Reference EC arithmetic (for verification & table precomputation) ----------

def ec_add_ref(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_ref(k: int, P, a: int, p: int):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add_ref(R, A, a, p)
        A = ec_add_ref(A, A, a, p)
        k >>= 1
    return R


# ---------- Number theory for j = 0 scale models ----------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return -1
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def cornacchia_4p(p: int):
    x0 = tonelli_shanks((-3) % p, p)
    if x0 < 0:
        return None
    if (x0 & 1) == 0:
        x0 = p - x0
    r0, r1 = 2 * p, x0
    lim = math.isqrt(4 * p)
    while r1 > lim:
        r0, r1 = r1, r0 % r1
    rem = 4 * p - r1 * r1
    if rem % 3 != 0:
        return None
    q = rem // 3
    v = math.isqrt(q)
    if v * v != q:
        return None
    return r1, v


def find_prime_j0_curve(bits: int):
    p = (1 << bits) - 3
    while p > 100:
        if p % 3 == 1 and is_prime(p):
            uv = cornacchia_4p(p)
            if uv is not None:
                u, v = uv
                traces = [u, -u]
                if (u + 3 * v) % 2 == 0:
                    traces.extend([(u + 3 * v) // 2, -(u + 3 * v) // 2])
                if (u - 3 * v) % 2 == 0:
                    traces.extend([(u - 3 * v) // 2, -(u - 3 * v) // 2])
                for r in sorted({p + 1 - t for t in traces if is_prime(p + 1 - t)}):
                    for b in range(1, 30):
                        for x in range(1, 100):
                            y = tonelli_shanks((x * x * x + b) % p, p)
                            if y > 0:
                                P = (x, y)
                                if ec_mul_ref(r, P, 0, p) is None:
                                    beta = next((pow(g, (p - 1) // 3, p) for g in range(2, 100)
                                                 if pow(g, (p - 1) // 3, p) != 1), None)
                                    if beta is None:
                                        continue
                                    phiP = ((beta * P[0]) % p, P[1])
                                    sq = tonelli_shanks((-3) % r, r)
                                    inv2 = pow(2, -1, r)
                                    lam1 = ((-1 + sq) * inv2) % r
                                    lam2 = ((-1 - sq) * inv2) % r
                                    if ec_mul_ref(lam1, P, 0, p) == phiP:
                                        lam = lam1
                                    elif ec_mul_ref(lam2, P, 0, p) == phiP:
                                        lam = lam2
                                    else:
                                        continue
                                    return {"bits": bits, "p": p, "a": 0, "b": b, "n": r, "P": P, "beta": beta, "lam": lam}
                                break
        p -= 6
    raise RuntimeError(f"No j=0 curve for bits={bits}")


# ---------- Batched 64-bit Montgomery-REDC DP Pollard Rho Engine ----------

def mix_hash(x: int) -> int:
    return ((x * 0x9E3779B97F4A7C15) >> 24) & 0xFFFFFFFF


def solve_batched_mont64_rho(
    p: int, a: int, n: int, P, Q,
    batch_size: int = 64, dp_bits: int = 7, L: int = 32,
    use_mu6: bool = False, beta: int = None, lam: int = None,
    seed: int = 549
):
    """
    Batched parallel DP Pollard rho using 64-bit Montgomery REDC and Montgomery batch inversion.
    Supports both negation-map (general Weierstrass curves) and mu_6-quotient (j = 0 curves).
    Returns (k_found, stats_dict).
    """
    mont = Mont64(p)
    p_inv = mont.p_inv
    half_p = p >> 1
    dp_mask = (1 << dp_bits) - 1
    max_trail = 16 * (1 << dp_bits)

    if use_mu6:
        assert a == 0 and beta is not None and lam is not None
        beta_m = mont.to_mont(beta)
        beta2_m = mont.to_mont((beta * beta) % p)
        lam2 = (lam * lam) % n

    # Precompute L affine walk steps S_i = [u_i]P + [v_i]Q in Montgomery form
    rng = random.Random(seed)
    step_x = []
    step_y = []
    step_u = []
    step_v = []
    for _ in range(L):
        u_i = rng.randrange(1, n)
        v_i = rng.randrange(1, n)
        S = ec_add_ref(ec_mul_ref(u_i, P, a, p), ec_mul_ref(v_i, Q, a, p), a, p)
        assert S is not None
        step_x.append(mont.to_mont(S[0]))
        step_y.append(mont.to_mont(S[1]))
        step_u.append(u_i)
        step_v.append(v_i)

    def spawn_walker():
        while True:
            aa = rng.randrange(1, n)
            bb = rng.randrange(1, n)
            R = ec_add_ref(ec_mul_ref(aa, P, a, p), ec_mul_ref(bb, Q, a, p), a, p)
            if R is not None:
                return mont.to_mont(R[0]), mont.to_mont(R[1]), aa, bb

    wx = [0] * batch_size
    wy = [0] * batch_size
    wa = [0] * batch_size
    wb = [0] * batch_size
    wlen = [0] * batch_size
    wprev1 = [-1] * batch_size
    wprev2 = [-1] * batch_size

    for i in range(batch_size):
        wx[i], wy[i], wa[i], wb[i] = spawn_walker()

    dp_table = {}
    ec_adds = 0
    escapes = 0
    t0 = time.perf_counter()

    while True:
        # 1. Canonicalize walkers, check DPs, choose step index, collect dx = step_x - wx
        idxs = [0] * batch_size
        dxs = [0] * batch_size
        dys = [0] * batch_size

        for i in range(batch_size):
            x = wx[i]
            y = wy[i]
            aa = wa[i]
            bb = wb[i]

            if use_mu6:
                # Canonicalize in Montgomery domain (any deterministic total order on the 3 x-images works!)
                x1 = mont.mul(x, beta_m)
                x2 = mont.mul(x, beta2_m)
                if x <= x1 and x <= x2:
                    ml = 1
                elif x1 <= x and x1 <= x2:
                    x, ml = x1, lam
                else:
                    x, ml = x2, lam2
                if y > half_p:
                    y = p - y
                    ml = (n - ml) % n
                if ml != 1:
                    aa = (aa * ml) % n
                    bb = (bb * ml) % n
            else:
                if y > half_p:
                    y = p - y
                    aa = (n - aa) % n
                    bb = (n - bb) % n

            wx[i], wy[i], wa[i], wb[i] = x, y, aa, bb

            h = mix_hash(x)
            if (h & dp_mask) == 0:
                if x in dp_table:
                    a0, b0 = dp_table[x]
                    db = (bb - b0) % n
                    if db != 0:
                        k_cand = ((a0 - aa) * pow(db, -1, n)) % n
                        if ec_mul_ref(k_cand, P, a, p) == Q:
                            dt = time.perf_counter() - t0
                            return k_cand, {
                                "ec_adds": ec_adds,
                                "escapes": escapes,
                                "batch_invs": mont.batch_invs,
                                "mod_invs": mont.invs,
                                "redc_muls": mont.muls,
                                "dps_stored": len(dp_table),
                                "wall_s": round(dt, 4),
                                "ec_adds_per_sec": int(ec_adds / max(1e-6, dt)),
                            }
                dp_table[x] = (aa, bb)
                wx[i], wy[i], wa[i], wb[i] = spawn_walker()
                wlen[i] = 0
                wprev1[i] = -1
                wprev2[i] = -1
                x, y = wx[i], wy[i]
                h = mix_hash(x)
            elif wlen[i] >= max_trail:
                wx[i], wy[i], wa[i], wb[i] = spawn_walker()
                wlen[i] = 0
                wprev1[i] = -1
                wprev2[i] = -1
                x, y = wx[i], wy[i]
                h = mix_hash(x)

            idx = (h >> 16) % L
            # Short 2-cycle / 3-cycle escape by shifting branch index
            if x == wprev2[i] or x == wprev1[i]:
                idx = (idx + 1) % L
                escapes += 1
            wprev2[i] = wprev1[i]
            wprev1[i] = x
            idxs[i] = idx

            sx = step_x[idx]
            sy = step_y[idx]
            dx = sx - x
            if dx < 0:
                dx += p
            dy = sy - y
            if dy < 0:
                dy += p
            dxs[i] = dx
            dys[i] = dy

        # 2. Single Montgomery batch inversion for all M walkers
        invs = mont.batch_inv(dxs)

        # 3. Complete M affine EC additions in Montgomery domain
        for i in range(batch_size):
            inv_dx = invs[i]
            if inv_dx == 0:
                # Rare collision with step point: respawn walker
                wx[i], wy[i], wa[i], wb[i] = spawn_walker()
                wlen[i] = 0
                continue
            idx = idxs[i]
            # lam_m = dy * inv_dx
            t1 = dys[i] * inv_dx
            m1 = ((t1 & MASK64) * p_inv) & MASK64
            lam_m = (t1 + m1 * p) >> 64
            if lam_m >= p:
                lam_m -= p
            # lam2_m = lam_m * lam_m
            t2 = lam_m * lam_m
            m2 = ((t2 & MASK64) * p_inv) & MASK64
            lam2_m = (t2 + m2 * p) >> 64
            if lam2_m >= p:
                lam2_m -= p
            # x3 = lam2_m - x1 - x2
            x1 = wx[i]
            x3 = lam2_m - x1 - step_x[idx]
            if x3 < 0:
                x3 += p
                if x3 < 0:
                    x3 += p
            # y3 = lam_m * (x1 - x3) - y1
            dx13 = x1 - x3
            if dx13 < 0:
                dx13 += p
            t3 = lam_m * dx13
            m3 = ((t3 & MASK64) * p_inv) & MASK64
            y3 = (t3 + m3 * p) >> 64
            if y3 >= p:
                y3 -= p
            y3 -= wy[i]
            if y3 < 0:
                y3 += p

            wx[i] = x3
            wy[i] = y3
            wa[i] = (wa[i] + step_u[idx]) % n
            wb[i] = (wb[i] + step_v[idx]) % n
            wlen[i] += 1
            mont.muls += 3
            ec_adds += 1


def benchmark_mont64_and_high_primes():
    """
    Verify exact 64-bit Montgomery REDC multiplication, batch inversion, and
    Montgomery EC addition against reference arithmetic on I-004 (48b), I-005 (56b),
    I-006 (64b), and edge-case 64-bit prime 2^64 - 59, plus measure throughput.
    """
    high_instances = [
        ("I-004", 48, 162565009918319, 51543341338057, (55781383506107, 38461373721516), (131339538292699, 62183831455782)),
        ("I-005", 56, 63425663461821931, 55138464812409912, (2902659709583502, 13124677644842889), (55161882799226548, 11763246483664373)),
        ("I-006", 64, 12620201406972129989, 12219958521592574080, (6671379121773678327, 5722309271444333696), (11179451187766664815, 1355459523490938014)),
        ("P64-59", 64, (1 << 64) - 59, 0, None, None),
    ]
    checks = 0
    throughputs = {}
    rng = random.Random(64549)

    for name, bits, p, a, P, Q in high_instances:
        mont = Mont64(p)
        # 1. Verify 64 random REDC multiplications
        for _ in range(64):
            x = rng.randrange(1, p)
            y = rng.randrange(1, p)
            got = mont.from_mont(mont.mul(mont.to_mont(x), mont.to_mont(y)))
            assert got == (x * y) % p
            checks += 1
        # 2. Verify arbitrary-length batch inversion (M = 64)
        vec = [rng.randrange(1, p) for _ in range(64)]
        vec_m = [mont.to_mont(v) for v in vec]
        invs_m = mont.batch_inv(vec_m)
        for v, im in zip(vec, invs_m):
            assert (v * mont.from_mont(im)) % p == 1
            checks += 1
        # 3. Verify Montgomery EC addition & measure 64-walker throughput on I-004, I-005, I-006
        if P is not None:
            ref_sum = ec_add_ref(P, Q, a, p)
            px, py = mont.to_mont(P[0]), mont.to_mont(P[1])
            qx, qy = mont.to_mont(Q[0]), mont.to_mont(Q[1])
            inv_dx = mont.batch_inv([mont.sub(qx, px)])[0]
            lam = mont.mul(mont.sub(qy, py), inv_dx)
            x3 = mont.sub(mont.sub(mont.mul(lam, lam), px), qx)
            y3 = mont.sub(mont.mul(lam, mont.sub(px, x3)), py)
            assert (mont.from_mont(x3), mont.from_mont(y3)) == ref_sum
            checks += 1

            # Micro-benchmark 100 batches of 64 EC adds = 6400 EC additions
            wx = [px] * 64
            wy = [py] * 64
            t0 = time.perf_counter()
            for _ in range(100):
                dxs = [mont.sub(qx, wx[i]) for i in range(64)]
                invs = mont.batch_inv(dxs)
                for i in range(64):
                    if invs[i] != 0:
                        lm = mont.mul(mont.sub(qy, wy[i]), invs[i])
                        nx = mont.sub(mont.sub(mont.mul(lm, lm), wx[i]), qx)
                        ny = mont.sub(mont.mul(lm, mont.sub(wx[i], nx)), wy[i])
                        wx[i], wy[i] = nx, ny
            dt = time.perf_counter() - t0
            throughputs[name] = int(6400 / max(1e-6, dt))
    return checks, throughputs


def main():
    t0 = time.perf_counter()

    # 1. Exact 64-bit Montgomery REDC & batch inversion verification on 48-64 bit primes
    mont_checks, high_tp = benchmark_mont64_and_high_primes()

    # 2. Solve I-001 (24b) and I-002 (32b, h=4) with batched Mont64 negation-map DP rho
    i001 = {
        "p": 16417519, "a": 10228913, "b": 11336049, "n": 16411033,
        "P": (652033, 2706993), "Q": (5663872, 15656523),
    }
    i002 = {
        "p": 2705429201, "a": 2326774431, "b": 562455903, "n": 676359617,
        "P": (1058556315, 2126765909), "Q": (93185477, 1999083140),
    }

    # Baseline M=1 (unbatched) vs M=64 (batched) on I-001
    k_i001_b1, st_i001_b1 = solve_batched_mont64_rho(
        i001["p"], i001["a"], i001["n"], i001["P"], i001["Q"],
        batch_size=1, dp_bits=6, seed=54901
    )
    assert ec_mul_ref(k_i001_b1, i001["P"], i001["a"], i001["p"]) == i001["Q"]

    k_i001, st_i001 = solve_batched_mont64_rho(
        i001["p"], i001["a"], i001["n"], i001["P"], i001["Q"],
        batch_size=64, dp_bits=6, seed=54901
    )
    assert k_i001 == k_i001_b1 and ec_mul_ref(k_i001, i001["P"], i001["a"], i001["p"]) == i001["Q"]

    k_i002, st_i002 = solve_batched_mont64_rho(
        i002["p"], i002["a"], i002["n"], i002["P"], i002["Q"],
        batch_size=64, dp_bits=8, seed=54902
    )
    assert ec_mul_ref(k_i002, i002["P"], i002["a"], i002["p"]) == i002["Q"]

    # 3. Solve deterministic 24-, 28-, and 32-bit prime-order j=0 scale models with batched mu_6 rho
    j0_specs = [
        (24, 6, 3),  # bits, dp_bits, trials
        (28, 7, 2),
        (32, 8, 2),
    ]
    j0_solves = 0
    j0_c6_vals = []
    j0_ec_total = 0
    j0_binv_total = 0
    j0_rows = []

    for bits, dp_b, trials in j0_specs:
        c = find_prime_j0_curve(bits)
        rng = random.Random(54900 + bits)
        c6_k = []
        ec_k = 0
        bi_k = 0
        tp_k = []
        for tr in range(trials):
            n_sec = rng.randrange(1, c["n"])
            Q = ec_mul_ref(n_sec, c["P"], 0, c["p"])
            k_got, st = solve_batched_mont64_rho(
                c["p"], 0, c["n"], c["P"], Q,
                batch_size=64, dp_bits=dp_b, use_mu6=True,
                beta=c["beta"], lam=c["lam"], seed=1000 * bits + tr
            )
            assert k_got == n_sec and ec_mul_ref(k_got, c["P"], 0, c["p"]) == Q
            j0_solves += 1
            c6_val = st["ec_adds"] / math.sqrt(c["n"])
            c6_k.append(c6_val)
            j0_c6_vals.append(c6_val)
            ec_k += st["ec_adds"]
            bi_k += st["batch_invs"]
            j0_ec_total += st["ec_adds"]
            j0_binv_total += st["batch_invs"]
            tp_k.append(st["ec_adds_per_sec"])
        j0_rows.append((bits, c["p"], c["b"], c["n"], trials, round(sum(c6_k) / trials, 4), ec_k, bi_k, int(sum(tp_k) / trials)))

    mean_j0_c6 = round(sum(j0_c6_vals) / len(j0_c6_vals), 4)
    c_i001 = round(st_i001["ec_adds"] / math.sqrt(i001["n"]), 4)
    c_i002 = round(st_i002["ec_adds"] / math.sqrt(i002["n"]), 4)
    elapsed_s = round(time.perf_counter() - t0, 3)

    print(f"T-0549 64-bit Montgomery-REDC Batched Parallel DP Pollard Rho ({elapsed_s}s)")
    print(f"  Mont64 + batch_inv verified on I-004(48b)/I-005(56b)/I-006(64b)/2^64-59: {mont_checks} exact checks")
    print(f"  High-prime 64-walker throughput (EC-adds/s): I-004={high_tp['I-004']}, I-005={high_tp['I-005']}, I-006={high_tp['I-006']}")
    print(f"  I-001 (24b, M=1 baseline): k={k_i001_b1}, ec_adds={st_i001_b1['ec_adds']}, invs={st_i001_b1['mod_invs']}, tp={st_i001_b1['ec_adds_per_sec']}/s")
    print(f"  I-001 (24b, M=64 batched): k={k_i001}, ec_adds={st_i001['ec_adds']} (c={c_i001}), batch_invs={st_i001['batch_invs']}, tp={st_i001['ec_adds_per_sec']}/s")
    print(f"  I-002 (32b, M=64 batched): k={k_i002}, ec_adds={st_i002['ec_adds']} (c={c_i002}), batch_invs={st_i002['batch_invs']}, tp={st_i002['ec_adds_per_sec']}/s")
    for bits, p_v, b_v, r_v, trs, c6_m, ec_k, bi_k, tp_m in j0_rows:
        print(f"  j=0 k={bits} (p={p_v}, b={b_v}, r={r_v}, {trs} solves): mean c_6={c6_m}, ec_adds={ec_k}, batch_invs={bi_k}, tp={tp_m}/s")

    out = {
        "ok": True,
        "mont64_checks_passed": mont_checks,
        "i001_k": k_i001,
        "i001_ec_adds": st_i001["ec_adds"],
        "i001_batch_invs": st_i001["batch_invs"],
        "i001_c_neg": c_i001,
        "i002_k": k_i002,
        "i002_ec_adds": st_i002["ec_adds"],
        "i002_batch_invs": st_i002["batch_invs"],
        "i002_c_neg": c_i002,
        "j0_solves_verified": j0_solves,
        "j0_mean_c6": mean_j0_c6,
        "j0_total_ec_adds": j0_ec_total,
        "j0_total_batch_invs": j0_binv_total,
        "total_verified_solves": j0_solves + 3,
        "elapsed_s": elapsed_s,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
