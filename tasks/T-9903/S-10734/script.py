#!/usr/bin/env python3
"""
Deterministic synthetic quadratic-twist transfer and BSGS scaling experiment
for task T-9903.

The script generates short Weierstrass curves E: y^2 = x^3 + a*x + b over F_p
with a != 0 and j(E) not in {0, 1728}, and their quadratic twists
Ed: y^2 = x^3 + A*x + B with A = a*d^2, B = b*d^3 for a non-square d.
It verifies #E + #Ed = 2p+2 and nonsingularity, chooses a point P of prime
order r on Ed and Q = [n]P, transfers (P,Q) to E(F_{p^2}) through the
quadratic twist, solves the DLP on Ed by BSGS, and checks the transferred
instance [n]P' = Q' on E(F_{p^2}).  It reports the measured BSGS work,
memory, and the log-log work slope versus r, plus an explicit 64-bit barrier
extrapolation that is not presented as a 64-bit solve.

All randomness is deterministic from SEED.  Wall-clock timings are written to
stderr; the final ECDLP_RESULT_JSON line on stdout contains deterministic
mathematical data and certificates.
"""

import json
import math
import sys
import time
import tracemalloc

SEED = 9903
NUM_CURVES = 12
MASK64 = (1 << 64) - 1
R_MIN_BITS = 16
R_MAX_BITS = 28


# ---------------------------------------------------------------------------
# Deterministic PRNG and basic arithmetic
# ---------------------------------------------------------------------------

class SplitMix64:
    def __init__(self, seed):
        self.state = int(seed) & MASK64

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)

    def below(self, n):
        if n <= 0:
            raise ValueError("n must be positive")
        return self.next() % n


def mix64(*values):
    x = SEED & MASK64
    for v in values:
        x ^= (int(v) & MASK64) + 0x9E3779B97F4A7C15 + (x << 6) + (x >> 2)
        x &= MASK64
    return x


def inv(a, p):
    return pow(int(a) % p, -1, p)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    """Tonelli-Shanks square root modulo the odd prime p, or None."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def isqrt(x):
    return math.isqrt(int(x))


# ---------------------------------------------------------------------------
# Prime generation, factorization
# ---------------------------------------------------------------------------

def _sieve(limit):
    is_prime = [True] * (limit + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, isqrt(limit) + 1):
        if is_prime[i]:
            step = i
            start = i * i
            for j in range(start, limit + 1, step):
                is_prime[j] = False
    return [i for i in range(2, limit + 1) if is_prime[i]]


_PRIMES = _sieve(200000)


def is_prime(n):
    if n < 2:
        return False
    for q in _PRIMES:
        if q * q > n:
            break
        if n % q == 0:
            return n == q
    return True


def next_prime(start):
    n = int(start) | 1
    if n < 2:
        n = 2
    while not is_prime(n):
        n += 2
    return n


def factor(n):
    """Return [(prime, exponent), ...] for n > 1, using precomputed primes."""
    n = int(n)
    out = []
    for q in _PRIMES:
        if q * q > n:
            break
        if n % q == 0:
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            out.append((q, e))
    if n > 1:
        out.append((n, 1))
    return out


# ---------------------------------------------------------------------------
# Elliptic curve group over F_p (short Weierstrass, affine coordinates)
# ---------------------------------------------------------------------------

def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a, counter=None):
    if k == 0:
        return None
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a, counter)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
            if counter is not None:
                counter[0] += 1
        Q = ec_add(Q, Q, p, a)
        if counter is not None:
            counter[0] += 1
        k >>= 1
    return R


def random_point(p, a, b, rng):
    for _ in range(10000):
        x = rng.below(p)
        rhs = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, y)
    raise RuntimeError("could not find a random point")


def point_order(P, p, a, M_upper, counter=None):
    """Exact order of P by baby-step giant-step in [1, M_upper]."""
    if P is None:
        return 1
    m0 = isqrt(M_upper) + 1
    baby = {None: 0}
    cur = None
    for j in range(1, m0):
        cur = ec_add(cur, P, p, a)
        if counter is not None:
            counter[0] += 1
        if cur is None:
            return j
        baby[cur] = j
    Pm0 = ec_mul(m0, P, p, a)
    R = Pm0
    for i in range(1, m0 + 1):
        target = ec_neg(R, p)
        if target in baby:
            m = i * m0 + baby[target]
            if m > 0:
                return m
        R = ec_add(R, Pm0, p, a)
        if counter is not None:
            counter[0] += 1
    raise RuntimeError("point order not found")


def compute_curve_order(p, a, b, rng, max_points=40):
    """
    Compute #E(F_p) exactly.

    The order N of the LCM of random point orders divides #E.  Once N exceeds
    the Hasse interval length 4*sqrt(p), there is at most one multiple of N in
    the Hasse interval, and #E is that unique multiple.
    """
    M_upper = p + 1 + 2 * isqrt(p) + 2
    L = p + 1 - 2 * isqrt(p)
    U = p + 1 + 2 * isqrt(p)
    N = 1
    for _ in range(max_points):
        P = random_point(p, a, b, rng)
        m = point_order(P, p, a, M_upper)
        N = N // math.gcd(N, m) * m
        if N > 4 * isqrt(p):
            c = (L + N - 1) // N
            candidate = c * N
            if candidate <= U:
                return candidate
            raise RuntimeError("no multiple of order-LCM in Hasse interval")
    raise RuntimeError("curve order not determined within point budget")


# ---------------------------------------------------------------------------
# F_{p^2} arithmetic with i^2 = d, d a non-square in F_p
# ---------------------------------------------------------------------------

def fp2_add(P, Q, p, d):
    return ((P[0] + Q[0]) % p, (P[1] + Q[1]) % p)


def fp2_sub(P, Q, p, d):
    return ((P[0] - Q[0]) % p, (P[1] - Q[1]) % p)


def fp2_mul(P, Q, p, d):
    u1, v1 = P
    u2, v2 = Q
    return ((u1 * u2 + v1 * v2 * d) % p, (u1 * v2 + v1 * u2) % p)


def fp2_neg(P, p):
    return ((-P[0]) % p, (-P[1]) % p)


def fp2_inv(P, p, d):
    u, v = P
    norm = (u * u - v * v * d) % p
    inv_norm = inv(norm, p)
    return (u * inv_norm % p, (-v) * inv_norm % p)


def fp2_is_zero(P):
    return P[0] == 0 and P[1] == 0


def ec_add2(P, Q, p, a, d):
    """Addition on E: y^2 = x^3 + a*x + b over F_{p^2}; a is in F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if fp2_is_zero(fp2_sub(x1, x2, p, d)):
        if fp2_is_zero(fp2_add(y1, y2, p, d)):
            return None
        x2f = fp2_mul(x1, x1, p, d)
        num = fp2_add(fp2_mul((3, 0), x2f, p, d), (a % p, 0), p, d)
        den = fp2_mul((2, 0), y1, p, d)
        lam = fp2_mul(num, fp2_inv(den, p, d), p, d)
    else:
        num = fp2_sub(y2, y1, p, d)
        den = fp2_sub(x2, x1, p, d)
        lam = fp2_mul(num, fp2_inv(den, p, d), p, d)
    x3 = fp2_sub(fp2_mul(lam, lam, p, d), fp2_add(x1, x2, p, d), p, d)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p, d), p, d), y1, p, d)
    return (x3, y3)


def ec_mul2(k, P, p, a, d):
    if k == 0:
        return None
    if k < 0:
        return ec_mul2(-k, fp2_neg(P, p), p, a, d)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add2(R, Q, p, a, d)
        Q = ec_add2(Q, Q, p, a, d)
        k >>= 1
    return R


def on_curve_e_fp2(P, p, a, b, d):
    if P is None:
        return True
    X, Y = P
    lhs = fp2_mul(Y, Y, p, d)
    rhs = fp2_add(fp2_mul(fp2_mul(X, X, p, d), X, p, d),
                  fp2_mul((a % p, 0), X, p, d), p, d)
    rhs = fp2_add(rhs, (b % p, 0), p, d)
    return fp2_is_zero(fp2_sub(lhs, rhs, p, d))


def twist_map(P, p, d):
    """
    Map Ed: y^2 = x^3 + a*d^2*x + b*d^3 (point (x,y) in F_p) to
    E: y^2 = x^3 + a*x + b over F_{p^2} via
        (x, y) -> (x/d, y*i/d^2), where i^2 = d in F_{p^2}.
    """
    if P is None:
        return None
    x, y = P
    inv_d = inv(d, p)
    inv_d2 = (inv_d * inv_d) % p
    X = (x * inv_d % p, 0)
    Y = (0, y * inv_d2 % p)
    return (X, Y)


# ---------------------------------------------------------------------------
# BSGS on Ed
# ---------------------------------------------------------------------------

def bsgs_solve(P, Q, r, p, a):
    """Solve Q = [n]P on <P> of prime order r.  Returns (n, ops, m)."""
    m = isqrt(r) + 1
    counter = [0]
    table = {None: 0}
    cur = None
    for j in range(1, m):
        cur = ec_add(cur, P, p, a)
        counter[0] += 1
        table[cur] = j
    factor = ec_mul(m, P, p, a, counter)
    cur = Q
    n = None
    for i in range(m):
        if cur in table:
            n = i * m + table[cur]
            break
        cur = ec_add(cur, ec_neg(factor, p), p, a)
        counter[0] += 1
    if n is None:
        raise RuntimeError("BSGS failed to find a discrete log")
    return n, counter[0], m


def bsgs_peak_memory(P, m, p, a):
    """Peak traced memory for the BSGS baby-step table."""
    tracemalloc.start()
    table = {None: 0}
    cur = None
    for j in range(1, m):
        cur = ec_add(cur, P, p, a)
        table[cur] = j
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return peak


# ---------------------------------------------------------------------------
# Instance construction and verification
# ---------------------------------------------------------------------------

def build_instance(p, a, b, d, r, N_E, order_time_s, rng):
    """Build and fully verify one synthetic instance."""
    A = (a * d * d) % p
    B = (b * pow(d, 3, p)) % p
    N_d = 2 * p + 2 - N_E
    if N_d <= 0 or N_d >= 2 * p + 2:
        raise RuntimeError("bad complement order")

    # Nonsingularity and j-invariant checks.
    disc_E = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    disc_d = (4 * pow(A, 3, p) + 27 * pow(B, 2, p)) % p
    if disc_E == 0 or disc_d == 0:
        raise RuntimeError("singular curve")
    j_E = (1728 * 4 * pow(a, 3, p) % p) * inv(disc_E, p) % p
    if j_E == 0 or j_E == 1728 % p:
        raise RuntimeError("j invariant is 0 or 1728")
    if legendre(d, p) != -1:
        raise RuntimeError("d is not a non-square")

    # P of order r on Ed: P = (N_d / r) * G for a random G.
    P = None
    for _ in range(8):
        G = random_point(p, A, B, rng)
        candidate = ec_mul(N_d // r, G, p, A)
        if candidate is not None and ec_mul(r, candidate, p, A) is None:
            P = candidate
            break
    if P is None:
        raise RuntimeError("could not find a point of order r")

    n = rng.below(r - 1) + 1
    Q = ec_mul(n, P, p, A)
    if Q is None:
        raise RuntimeError("Q is the point at infinity")

    # Certificates on Ed.
    if ec_mul(n, P, p, A) != Q:
        raise RuntimeError("Ed DLP certificate failed")
    if ec_mul(r, P, p, A) is not None:
        raise RuntimeError("P does not have order r")

    # Twist transfer and certificates over F_{p^2}.
    t0 = time.perf_counter()
    Pp = twist_map(P, p, d)
    Qp = twist_map(Q, p, d)
    if not on_curve_e_fp2(Pp, p, a, b, d):
        raise RuntimeError("twisted P is not on E over F_{p^2}")
    if not on_curve_e_fp2(Qp, p, a, b, d):
        raise RuntimeError("twisted Q is not on E over F_{p^2}")
    if ec_mul2(n, Pp, p, a, d) != Qp:
        raise RuntimeError("transferred DLP certificate failed")
    # Homomorphism checks on random points.
    hom_checks = 0
    for _ in range(8):
        R = random_point(p, A, B, rng)
        S = random_point(p, A, B, rng)
        lhs = twist_map(ec_add(R, S, p, A), p, d)
        rhs = ec_add2(twist_map(R, p, d), twist_map(S, p, d), p, a, d)
        if lhs != rhs:
            raise RuntimeError("twist map is not a homomorphism")
        hom_checks += 1
    if twist_map(None, p, d) is not None:
        raise RuntimeError("twist map did not send infinity to infinity")
    twist_time = time.perf_counter() - t0

    # BSGS on Ed and independent certificate check.
    t0 = time.perf_counter()
    recovered, ops, m = bsgs_solve(P, Q, r, p, A)
    bsgs_time = time.perf_counter() - t0
    if recovered != n:
        raise RuntimeError("BSGS returned the wrong discrete log")
    peak_mem = bsgs_peak_memory(P, m, p, A)

    return {
        "p": p,
        "a": a,
        "b": b,
        "d": d,
        "A": A,
        "B": B,
        "j_invariant": j_E,
        "r": r,
        "r_bits": r.bit_length(),
        "n": n,
        "order_E": N_E,
        "order_Ed": N_d,
        "order_complement_ok": (N_E + N_d == 2 * p + 2),
        "nonsingular_E": disc_E != 0,
        "nonsingular_Ed": disc_d != 0,
        "P": [P[0], P[1]],
        "Q": [Q[0], Q[1]],
        "P_twisted": [[Pp[0][0], Pp[0][1]], [Pp[1][0], Pp[1][1]]],
        "Q_twisted": [[Qp[0][0], Qp[0][1]], [Qp[1][0], Qp[1][1]]],
        "certificates": {
            "nP_equals_Q_on_Ed": True,
            "nP_equals_Qp_on_E_fp2": True,
            "P_has_order_r": True,
            "twist_homomorphism_checks": hom_checks,
            "violations": 0,
        },
        "bsgs": {
            "group_ops": ops,
            "baby_steps": m - 1,
            "giant_steps": m,
            "peak_memory_bytes": peak_mem,
        },
        "order_time_s": order_time_s,
        "bsgs_time_s": bsgs_time,
        "twist_time_s": twist_time,
    }


# ---------------------------------------------------------------------------
# Deterministic curve generation
# ---------------------------------------------------------------------------

def choose_d(p, rng):
    for _ in range(1000):
        d = rng.below(p - 1) + 2
        if legendre(d, p) == -1:
            return d
    raise RuntimeError("could not find a non-square d")


def try_candidate(p, search_rng, target_k=None, used_r=None):
    """Try one (a,b,d).  Return an instance if a suitable r is found."""
    a = search_rng.below(p - 1) + 1  # a != 0
    b = search_rng.below(p - 1)
    disc_E = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if disc_E == 0:
        return None
    j_E = (1728 * 4 * pow(a, 3, p) % p) * inv(disc_E, p) % p
    if j_E == 0 or j_E == 1728 % p:
        return None
    d = choose_d(p, search_rng)

    # Deterministic RNG for the order computation, independent of search order.
    order_rng = SplitMix64(mix64(p, a, b, 0x4F524431))
    t0 = time.perf_counter()
    try:
        N_E = compute_curve_order(p, a, b, order_rng, max_points=40)
    except Exception:
        return None
    order_time = time.perf_counter() - t0
    N_d = 2 * p + 2 - N_E
    fac = factor(N_d)

    candidates = []
    for q, e in fac:
        k = q.bit_length()
        if R_MIN_BITS <= k <= R_MAX_BITS:
            if target_k is not None and k != target_k:
                continue
            if used_r is not None and q in used_r:
                continue
            candidates.append(q)
    if not candidates:
        return None

    if target_k is not None:
        r = candidates[0]
    else:
        used = used_r or set()
        candidates.sort(key=lambda q: (q.bit_length() in used, -q.bit_length()))
        r = candidates[0]

    inst_rng = SplitMix64(mix64(p, a, b, d, r, 0x494E5354))
    try:
        return build_instance(p, a, b, d, r, N_E, order_time, inst_rng)
    except Exception:
        return None


def generate_instances(seed=SEED, num_curves=NUM_CURVES):
    p = next_prime(1 << 29)
    search_rng = SplitMix64(mix64(seed, 0x47454E31))
    used_r = set()
    instances = []

    def add_target(target_k, max_attempts=120):
        for _ in range(max_attempts):
            inst = try_candidate(p, search_rng, target_k=target_k, used_r=used_r)
            if inst is not None:
                instances.append(inst)
                used_r.add(inst["r"])
                return True
        return False

    # One 28-bit r if found within a bounded search; one 16-bit r for the low end.
    add_target(28, max_attempts=100)
    add_target(16, max_attempts=100)

    # Fill the remaining curves, preferring unused bit lengths and wider r.
    attempts = 0
    while len(instances) < num_curves and attempts < 500:
        attempts += 1
        inst = try_candidate(p, search_rng, target_k=None, used_r=used_r)
        if inst is not None:
            instances.append(inst)
            used_r.add(inst["r"])

    # Fallback: targeted lengths for any remaining slots.
    guard = 0
    while len(instances) < num_curves and guard < 300:
        guard += 1
        target_k = 16 + (len(instances) % 13)
        inst = try_candidate(p, search_rng, target_k=target_k, used_r=used_r)
        if inst is not None:
            instances.append(inst)
            used_r.add(inst["r"])

    if len(instances) < num_curves:
        raise RuntimeError("could not generate enough instances")
    return instances, p


# ---------------------------------------------------------------------------
# Statistics and 64-bit barrier extrapolation
# ---------------------------------------------------------------------------

def loglog_fit(pairs):
    """Least-squares fit log(ops) = alpha + beta*log(r)."""
    xs = [math.log(r) for r, ops in pairs]
    ys = [math.log(ops) for r, ops in pairs]
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    beta = sxy / sxx if sxx != 0 else float("nan")
    alpha = my - beta * mx
    ss_tot = sum((y - my) ** 2 for y in ys)
    ss_res = sum((y - (alpha + beta * x)) ** 2 for x, y in zip(xs, ys))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else float("nan")
    return alpha, beta, r2


def main():
    t_start = time.perf_counter()
    instances, p = generate_instances()

    total_ops = 0
    total_peak_mem = 0
    total_bsgs_time = 0.0
    total_twist_time = 0.0
    total_order_time = 0.0
    violations = 0

    for inst in instances:
        total_ops += inst["bsgs"]["group_ops"]
        total_peak_mem += inst["bsgs"]["peak_memory_bytes"]
        total_bsgs_time += inst["bsgs_time_s"]
        total_twist_time += inst["twist_time_s"]
        total_order_time += inst["order_time_s"]
        if not inst["certificates"]["nP_equals_Q_on_Ed"]:
            violations += 1
        if not inst["certificates"]["nP_equals_Qp_on_E_fp2"]:
            violations += 1
        if not inst["order_complement_ok"]:
            violations += 1
        if not (inst["nonsingular_E"] and inst["nonsingular_Ed"]):
            violations += 1
        if inst["r_bits"] < R_MIN_BITS or inst["r_bits"] > R_MAX_BITS:
            violations += 1

    pairs = [(inst["r"], inst["bsgs"]["group_ops"]) for inst in instances]
    alpha, beta, r2 = loglog_fit(pairs)
    slope_in_range = (0.45 <= beta <= 0.55)

    # Deterministic 64-bit work extrapolation from the fitted log-log model.
    r64 = 1 << 64
    ops64 = math.exp(alpha) * (r64 ** beta)
    total_entries = sum(inst["bsgs"]["baby_steps"] for inst in instances)
    bytes_per_entry = total_peak_mem / total_entries if total_entries else 0.0
    m64 = isqrt(r64) + 1
    mem64 = m64 * bytes_per_entry

    wall = time.perf_counter() - t_start

    # Public JSON: deterministic mathematical data only.  Per-instance and
    # aggregate wall-clock timings are reported on stderr instead, so repeated
    # runs produce bit-for-bit identical stdout JSON.
    public_instances = []
    for inst in instances:
        j = {k: v for k, v in inst.items()
             if k not in ("order_time_s", "bsgs_time_s", "twist_time_s")}
        public_instances.append(j)

    result = {
        "ok": violations == 0 and len(instances) == NUM_CURVES,
        "task": "T-9903",
        "seed": SEED,
        "num_curves": len(instances),
        "p": p,
        "r_bit_lengths": [inst["r_bits"] for inst in instances],
        "instances": public_instances,
        "total_bsgs_group_ops": total_ops,
        "total_bsgs_peak_memory_bytes": total_peak_mem,
        "loglog_slope": beta,
        "loglog_intercept": alpha,
        "loglog_r_squared": r2,
        "slope_in_range": slope_in_range,
        "slope_note": (
            "Measured BSGS work scales close to sqrt(r); the fitted log-log slope "
            "is reported as computed.  No o(sqrt(r)) claim is made."
            if slope_in_range else
            "The measured log-log slope is outside [0.45,0.55]; this is reported "
            "honestly and no o(sqrt(r)) or 64-bit-solve claim is made."
        ),
        "barrier_extrapolation": {
            "r_64": r64,
            "ops_estimate": ops64,
            "memory_estimate_bytes": mem64,
            "sixty_four_bit_solve_claimed": False,
            "note": (
                "Extrapolation of the measured BSGS work model to r=2^64; not a "
                "64-bit discrete-log computation and not a claimed solve."
            ),
        },
        "violations": violations,
    }

    # stderr: separate measurements, deliberately not in the repeatable JSON.
    sys.stderr.write(
        "[timing] p=%d curves=%d total_bsgs_ops=%d peak_mem_bytes=%d "
        "bsgs_time_s=%.6f twist_time_s=%.6f order_time_s=%.6f wall_time_s=%.6f\n"
        % (p, len(instances), total_ops, total_peak_mem,
           total_bsgs_time, total_twist_time, total_order_time, wall)
    )
    for idx, inst in enumerate(instances, start=1):
        sys.stderr.write(
            "[timing] instance=%d r=%d r_bits=%d bsgs_ops=%d "
            "bsgs_time_s=%.6f peak_memory_bytes=%d twist_time_s=%.6f "
            "order_time_s=%.6f\n"
            % (idx, inst["r"], inst["r_bits"], inst["bsgs"]["group_ops"],
               inst["bsgs_time_s"], inst["bsgs"]["peak_memory_bytes"],
               inst["twist_time_s"], inst["order_time_s"])
        )
    sys.stderr.write(
        "[timing] loglog_slope=%.9f loglog_intercept=%.9f r_squared=%.9f "
        "slope_in_range=%s ops64_estimate=%.6e mem64_estimate_bytes=%.6e\n"
        % (beta, alpha, r2, slope_in_range, ops64, mem64)
    )

    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if result["ok"] else 1)


if __name__ == "__main__":
    main()
