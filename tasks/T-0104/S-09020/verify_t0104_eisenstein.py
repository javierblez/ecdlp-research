#!/usr/bin/env python3
r"""Pure-stdlib reproducible verifier for T-0104:
Eisenstein-Ring GLV Lattice Sharpness, Order-6 Unit Classification, Crandall
Pseudo-Mersenne Folding, and Calibrated G6-Folded vs Plain DP Pollard-Rho
Baseline across Certified Pseudo-Mersenne j = 0 CM Curves (k = 16, 18, 20, 22).

Pure Python stdlib, deterministic, timing-free ECDLP_RESULT_JSON.
No o(sqrt(r)) claim is made.
"""

import hashlib
import json
import math
import random
import statistics


# ---------------------------------------------------------------------------
# Pure-stdlib primality, Tonelli-Shanks, Cornacchia, and j=0 curve arithmetic
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_3(p: int):
    """Find positive integers (a, b) with p = a^2 + 3*b^2 for prime p == 1 (mod 3)."""
    r = tonelli_shanks((p - 3) % p, p)
    assert r is not None
    for rr in (r, (-r) % p):
        u, v = p, rr
        while v * v > p:
            u, v = v, u % v
        rem = p - v * v
        if rem >= 0 and rem % 3 == 0:
            b = math.isqrt(rem // 3)
            if b * b == rem // 3:
                return v, b
    raise RuntimeError(f"Cornacchia failed for p={p}")


def find_cube_root_of_unity(p: int) -> int:
    """Return primitive cube root of unity beta != 1 mod p (beta^2 + beta + 1 == 0 mod p)."""
    s = tonelli_shanks((p - 3) % p, p)
    assert s is not None
    inv2 = (p + 1) // 2
    beta = ((-1 + s) * inv2) % p
    assert beta != 1 and (beta * beta + beta + 1) % p == 0
    return beta


class J0Curve:
    """j = 0 CM curve E_b / F_p : y^2 = x^3 + b (a = 0, p == 1 mod 3)."""

    def __init__(self, p: int, b: int):
        self.p = p
        self.b = b % p
        assert self.b != 0 and p % 3 == 1
        self.beta = find_cube_root_of_unity(p)
        self.beta2 = (self.beta * self.beta) % p

    def on_curve(self, P) -> bool:
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.b)) % self.p == 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def phi(self, P):
        if P is None:
            return None
        return ((self.beta * P[0]) % self.p, P[1])

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul_unreduced(self, k: int, P):
        """Genuinely unreduced binary double-and-add (never reduces k mod r)."""
        if k == 0 or P is None:
            return None
        if k < 0:
            k = -k
            P = self.neg(P)
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R

    def find_point(self):
        p = self.p
        for x in range(1, 500):
            rhs = (x * x * x + self.b) % p
            y = tonelli_shanks(rhs, p)
            if y is not None and y != 0:
                return (x, y)
        raise RuntimeError("No point found")

    def canonical_g6(self, P):
        """Canonical representative of G6-orbit {(beta^e * x, +-y)} with minimal x and y <= p//2.
        Returns (canon_pt, e_applied, sign_applied) so canon_pt = sign * phi^e(P)."""
        if P is None:
            return None, 0, 1
        x, y = P
        p = self.p
        x1 = (self.beta * x) % p
        x2 = (self.beta2 * x) % p
        if x <= x1 and x <= x2:
            cx, e = x, 0
        elif x1 <= x and x1 <= x2:
            cx, e = x1, 1
        else:
            cx, e = x2, 2
        ny = (-y) % p
        if y <= ny:
            return (cx, y), e, 1
        else:
            return (cx, ny), e, -1


def generate_certified_j0_pseudomersenne(k_bits: int):
    """Deterministically find smallest sparse c > 0 with p = 2^k - c prime, p == 1 (mod 3),
    and smallest b >= 1 such that E_b: y^2 = x^3 + b has prime order r (cofactor h = 1)."""
    base = 1 << k_bits
    for c in range(1, 20000, 2):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        # Candidate CM orders from 4*p = t^2 + 3*y^2
        a, b_cm = cornacchia_3(p)
        t0, y0 = 2 * a, 2 * b_cm
        cand_traces = [
            (t0, y0), (-t0, y0),
            ((t0 + 3 * y0) // 2, (t0 - y0) // 2),
            (-(t0 + 3 * y0) // 2, (t0 - y0) // 2),
            ((t0 - 3 * y0) // 2, (t0 + y0) // 2),
            (-(t0 - 3 * y0) // 2, (t0 + y0) // 2),
        ]
        # Filter to prime candidate orders r = p + 1 - t
        prime_cands = [(p + 1 - t, t, y) for (t, y) in cand_traces if is_prime(p + 1 - t)]
        if not prime_cands:
            continue
        for b_curve in range(1, 50):
            E = J0Curve(p, b_curve)
            P = E.find_point()
            matched = []
            for r_cand, t_cand, y_cand in prime_cands:
                if E.mul_unreduced(r_cand, P) is None:
                    matched.append((r_cand, t_cand, y_cand))
            if len(matched) == 1:
                r, t, y = matched[0]
                # Certify unreduced [r]P = O, [r-1]P = -P, and Hasse uniqueness
                assert E.on_curve(P)
                assert E.mul_unreduced(r, P) is None
                assert E.mul_unreduced(r - 1, P) == E.neg(P)
                assert 2 * r > p + 1 + 2 * math.isqrt(p)
                assert 4 * p == t * t + 3 * y * y
                assert (t - y) % 2 == 0
                # Find eigenvalue lam of phi(P) = [lam]P with lam^2 + lam + 1 == 0 mod r
                lam0 = find_cube_root_of_unity(r)
                lam1 = (-1 - lam0) % r
                phiP = E.phi(P)
                if E.mul_unreduced(lam0, P) == phiP:
                    lam = lam0
                else:
                    assert E.mul_unreduced(lam1, P) == phiP
                    lam = lam1
                # Exact shortest GLV vector via Eisenstein factorization (t-2+y)/2, y
                u0 = (t - 2 + y) // 2
                v0 = y
                # Orient (u0, v0) or its conjugate so r | (u0 + v0 * lam)
                glv_v = None
                for cand_u, cand_v in (
                    (u0, v0), (u0, -v0), (v0, u0), (v0, -u0),
                    (u0 - v0, u0), (u0 - v0, -v0), (u0, u0 - v0), (-u0, v0 - u0),
                ):
                    if (cand_u + cand_v * lam) % r == 0 and (cand_u * cand_u - cand_u * cand_v + cand_v * cand_v) == r:
                        glv_v = (cand_u, cand_v)
                        break
                assert glv_v is not None, "Exact Eisenstein shortest GLV vector not found"
                return {
                    "k": k_bits,
                    "c": c,
                    "p": p,
                    "b": b_curve,
                    "r": r,
                    "t": t,
                    "y": y,
                    "beta": E.beta,
                    "lam": lam,
                    "P": P,
                    "glv_shortest": glv_v,
                    "curve": E,
                }
    raise RuntimeError(f"No pseudo-Mersenne j=0 prime-order curve found for k={k_bits}")


# ---------------------------------------------------------------------------
# Calibrated Plain DP Pollard Rho vs G6-Folded DP Pollard Rho (with escape)
# ---------------------------------------------------------------------------

def plain_dp_rho(E: J0Curve, P, Q, r: int, seed: int, J: int = 32):
    """Standard Teske k-adding DP Pollard rho (no automorphism folding)."""
    rng = random.Random(seed)
    dp_bits = max(1, int(round(math.log2(max(2.0, math.sqrt(r) / 24.0)))))
    dp_mask = (1 << dp_bits) - 1
    steps_a = [rng.randrange(1, r) for _ in range(J)]
    steps_b = [rng.randrange(1, r) for _ in range(J)]
    step_pts = [E.add(E.mul_unreduced(a, P), E.mul_unreduced(b, Q)) for a, b in zip(steps_a, steps_b)]

    dp_table = {}
    ops = 0
    max_ops = int(40 * math.sqrt(r)) + 500
    trail_cap = (1 << dp_bits) * 20

    while ops < max_ops:
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X = E.add(E.mul_unreduced(a, P), E.mul_unreduced(b, Q))
        trail_len = 0
        while ops < max_ops and trail_len < trail_cap:
            if X is None:
                break
            x = X[0]
            if (x & dp_mask) == 0:
                if X in dp_table:
                    a0, b0 = dp_table[X]
                    db = (b - b0) % r
                    if db != 0:
                        n_rec = ((a0 - a) * pow(db, -1, r)) % r
                        if E.mul_unreduced(n_rec, P) == Q:
                            return n_rec, ops
                    break
                dp_table[X] = (a, b)
            idx = (x * 2654435761 >> 16) & (J - 1)
            X = E.add(X, step_pts[idx])
            a = (a + steps_a[idx]) % r
            b = (b + steps_b[idx]) % r
            ops += 1
            trail_len += 1
    return None, ops


def g6_dp_rho(E: J0Curve, P, Q, r: int, lam: int, seed: int, J: int = 32):
    """Calibrated G6-folded DP Pollard rho on j=0 CM curves with deterministic 2/4/6-cycle escape."""
    rng = random.Random(seed)
    dp_bits = max(1, int(round(math.log2(max(2.0, math.sqrt(r / 6.0) / 24.0)))))
    dp_mask = (1 << dp_bits) - 1
    lam_pows = (1, lam, (lam * lam) % r)

    steps_a = [rng.randrange(1, r) for _ in range(J)]
    steps_b = [rng.randrange(1, r) for _ in range(J)]
    step_pts = [E.add(E.mul_unreduced(a, P), E.mul_unreduced(b, Q)) for a, b in zip(steps_a, steps_b)]

    dp_table = {}
    ops = 0
    escapes = 0
    max_ops = int(40 * math.sqrt(r)) + 500
    trail_cap = (1 << dp_bits) * 20

    while ops < max_ops:
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X_raw = E.add(E.mul_unreduced(a, P), E.mul_unreduced(b, Q))
        X, e, sgn = E.canonical_g6(X_raw)
        mult = (sgn * lam_pows[e]) % r
        a = (a * mult) % r
        b = (b * mult) % r

        recent_x = []
        trail_len = 0
        while ops < max_ops and trail_len < trail_cap:
            if X is None:
                break
            x = X[0]
            if (x & dp_mask) == 0:
                if X in dp_table:
                    a0, b0 = dp_table[X]
                    db = (b - b0) % r
                    if db != 0:
                        n_rec = ((a0 - a) * pow(db, -1, r)) % r
                        if E.mul_unreduced(n_rec, P) == Q:
                            return n_rec, ops, escapes
                    break
                dp_table[X] = (a, b)

            idx = (x * 2654435761 >> 16) & (J - 1)
            # Deterministic fruitless-cycle escape if x revisits within lag <= 6
            if x in recent_x:
                idx = (idx + 1 + len(recent_x)) & (J - 1)
                escapes += 1
            if len(recent_x) == 6:
                recent_x.pop(0)
            recent_x.append(x)

            X_next = E.add(X, step_pts[idx])
            a = (a + steps_a[idx]) % r
            b = (b + steps_b[idx]) % r
            X, e, sgn = E.canonical_g6(X_next)
            mult = (sgn * lam_pows[e]) % r
            a = (a * mult) % r
            b = (b * mult) % r
            ops += 1
            trail_len += 1
    return None, ops, escapes


def main():
    # 1. Exhaustively verify Eisenstein unit classification over [-20, 20]^2
    units = []
    for u in range(-20, 21):
        for v in range(-20, 21):
            if u * u - u * v + v * v == 1:
                units.append((u, v))
    expected_units = sorted([(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1)])
    units_exact = (sorted(units) == expected_units)

    # 2. Generate and certify 4 pseudo-Mersenne j=0 prime-order curves at k = 16, 18, 20, 22
    curves = {}
    for k in (16, 18, 20, 22):
        curves[k] = generate_certified_j0_pseudomersenne(k)

    # 3. Verify Crandall pseudo-Mersenne folding H*2^k + L == L + c*H (mod p) & GLV lattice sharpness
    crandall_ok = 0
    crandall_total = 0
    glv_sharp_all = True
    orbit_inv_ok = 0
    rng_check = random.Random(20260104)

    for k in (16, 18, 20, 22):
        cv = curves[k]
        E, p, c, r, lam, P = cv["curve"], cv["p"], cv["c"], cv["r"], cv["lam"], cv["P"]
        u0, v0 = cv["glv_shortest"]
        norm0 = u0 * u0 - u0 * v0 + v0 * v0
        if not (norm0 == r and (u0 + v0 * lam) % r == 0 and 3 * (u0 * u0 + v0 * v0) >= 2 * r):
            glv_sharp_all = False
        # Check G6 orbit invariance on 10 points per curve
        for j in range(10):
            pt = E.mul_unreduced(rng_check.randrange(1, r), P)
            x, y = pt
            all_on = True
            for e_pow in (1, E.beta, E.beta2):
                for sgn in (1, -1):
                    if not E.on_curve(((e_pow * x) % p, (sgn * y) % p)):
                        all_on = False
            if all_on:
                orbit_inv_ok += 1
        # Check Crandall pseudo-Mersenne folding on 25 random 2k-bit products per curve
        mask = (1 << k) - 1
        for _ in range(25):
            x_val = rng_check.randrange(p)
            y_val = rng_check.randrange(p)
            prod = x_val * y_val
            H = prod >> k
            L = prod & mask
            folded = L + c * H
            crandall_total += 1
            if folded % p == prod % p:
                crandall_ok += 1

    # 4. Calibrated benchmark: Plain DP Pollard rho vs G6-folded DP Pollard rho across k = 16, 18, 20, 22
    bench = {}
    rng_bench = random.Random(20260105)
    for k, trials in ((16, 60), (18, 45), (20, 30), (22, 16)):
        cv = curves[k]
        E, P, r, lam = cv["curve"], cv["P"], cv["r"], cv["lam"]
        plain_ops = []
        g6_ops = []
        plain_ok = 0
        g6_ok = 0
        for i in range(trials):
            n_true = rng_bench.randrange(1, r)
            Q = E.mul_unreduced(n_true, P)
            n_p, op_p = plain_dp_rho(E, P, Q, r, seed=100000 + k * 1000 + i)
            if n_p == n_true and E.mul_unreduced(n_p, P) == Q:
                plain_ok += 1
            plain_ops.append(op_p)

            n_g, op_g, _ = g6_dp_rho(E, P, Q, r, lam, seed=200000 + k * 1000 + i)
            if n_g == n_true and E.mul_unreduced(n_g, P) == Q:
                g6_ok += 1
            g6_ops.append(op_g)

        mp = statistics.mean(plain_ops)
        mg = statistics.mean(g6_ops)
        sqrt_r = math.sqrt(r)
        bench[k] = {
            "trials": trials,
            "plain_solved": plain_ok,
            "g6_solved": g6_ok,
            "plain_mean_ops": round(mp, 2),
            "g6_mean_ops": round(mg, 2),
            "plain_ratio_sqrt_r": round(mp / sqrt_r, 4),
            "g6_ratio_sqrt_r": round(mg / sqrt_r, 4),
            "g6_ratio_sqrt_r_div_6": round(mg / math.sqrt(r / 6.0), 4),
            "measured_speedup": round(mp / mg, 4),
        }

    all_solved = all(
        bench[k]["plain_solved"] == bench[k]["trials"]
        and bench[k]["g6_solved"] == bench[k]["trials"]
        for k in (16, 18, 20, 22)
    )
    speedups_in_band = all(1.7 <= bench[k]["measured_speedup"] <= 3.3 for k in (16, 18, 20, 22))

    summary = {
        "eisenstein_unit_count": len(units),
        "eisenstein_units_exact": units_exact,
        "glv_sharp_all": glv_sharp_all,
        "orbit_inv_ok": orbit_inv_ok,
        "crandall_ok": crandall_ok,
        "crandall_total": crandall_total,
        "k16_p": curves[16]["p"],
        "k16_c": curves[16]["c"],
        "k16_b": curves[16]["b"],
        "k16_r": curves[16]["r"],
        "k18_p": curves[18]["p"],
        "k18_c": curves[18]["c"],
        "k18_b": curves[18]["b"],
        "k18_r": curves[18]["r"],
        "k20_p": curves[20]["p"],
        "k20_c": curves[20]["c"],
        "k20_b": curves[20]["b"],
        "k20_r": curves[20]["r"],
        "k22_p": curves[22]["p"],
        "k22_c": curves[22]["c"],
        "k22_b": curves[22]["b"],
        "k22_r": curves[22]["r"],
        "k16_plain_ratio": bench[16]["plain_ratio_sqrt_r"],
        "k16_g6_ratio": bench[16]["g6_ratio_sqrt_r"],
        "k16_speedup": bench[16]["measured_speedup"],
        "k18_plain_ratio": bench[18]["plain_ratio_sqrt_r"],
        "k18_g6_ratio": bench[18]["g6_ratio_sqrt_r"],
        "k18_speedup": bench[18]["measured_speedup"],
        "k20_plain_ratio": bench[20]["plain_ratio_sqrt_r"],
        "k20_g6_ratio": bench[20]["g6_ratio_sqrt_r"],
        "k20_speedup": bench[20]["measured_speedup"],
        "k22_plain_ratio": bench[22]["plain_ratio_sqrt_r"],
        "k22_g6_ratio": bench[22]["g6_ratio_sqrt_r"],
        "k22_speedup": bench[22]["measured_speedup"],
        "all_solved": all_solved,
        "speedups_in_band": speedups_in_band,
        "all_checks_pass": bool(
            units_exact
            and glv_sharp_all
            and orbit_inv_ok == 40
            and crandall_ok == crandall_total
            and all_solved
            and speedups_in_band
        ),
    }

    print("=== Certified Pseudo-Mersenne j=0 Prime-Order Curves ===")
    for k in (16, 18, 20, 22):
        cv = curves[k]
        print(
            f"  k={k}: p=2^{k}-{cv['c']}={cv['p']}, b={cv['b']}, r={cv['r']}, "
            f"glv_v={cv['glv_shortest']} (N={cv['r']})"
        )
    print("=== Plain vs G6-Folded DP Pollard Rho Scaling (theory speedup sqrt(6) = 2.4495) ===")
    for k in (16, 18, 20, 22):
        row = bench[k]
        print(
            f"  k={k} ({row['trials']} trials): plain={row['plain_mean_ops']} ({row['plain_ratio_sqrt_r']}*sqrt(r)), "
            f"G6={row['g6_mean_ops']} ({row['g6_ratio_sqrt_r']}*sqrt(r)), speedup={row['measured_speedup']}x"
        )
    assert summary["all_checks_pass"], "One or more T-0104 checks failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
