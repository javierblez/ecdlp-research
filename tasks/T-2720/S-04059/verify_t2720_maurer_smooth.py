import json
import math
import random
import time

t0 = time.time()

def is_prime(n):
    if n < 2: return False
    if n in (2, 3): return True
    if n % 2 == 0 or n % 3 == 0: return False
    # Deterministic Miller-Rabin for n < 2^32
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 7, 61):
        if a >= n: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else:
            return False
    return True

def pick_primes(bits, count):
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    step = (hi - lo) // (count + 1)
    res = []
    for i in range(1, count + 1):
        x = lo + i * step
        if x % 2 == 0: x += 1
        while not is_prime(x):
            x += 2
        res.append(x)
    return res

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)

def ec_mul(k, P, a, p):
    if k == 0 or P is None: return None
    if k < 0:
        P = ec_neg(P, p); k = -k
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p); k >>= 1
    return R

def tonelli_sqrt(n, p):
    n %= p
    if n == 0: return 0
    if pow(n, (p - 1) // 2, p) != 1: return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p
    return r

def point_order_in_hasse(P, a, p):
    # Shanks BSGS in Hasse interval [p + 1 - H, p + 1 + H]
    H = math.isqrt(4 * p) + 1
    lo = p + 1 - H
    hi = p + 1 + H
    m = math.isqrt(2 * H) + 1
    # Baby steps: j*P for j in 0..m-1, store x-coord -> (y, j) or point -> j
    # Use full point -> j (exact, clean)
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, a, p)
    # Giant step: step = -m*P; start at (p+1)*P? Better: start at lo*P and step by +m*P
    # Actually: find M in [lo, hi] with M*P = O <=> (lo + i*m + j)*P = O <=> (lo + i*m)*P = -j*P
    # Even simpler: giant step G = m*P; check (lo + i*m)*P == (-j)*P <=> -((lo + i*m)*P) in table
    G = cur  # m*P
    cur_g = ec_mul(lo, P, a, p)
    cands = []
    steps = (hi - lo) // m + 2
    for i in range(steps):
        neg_g = ec_neg(cur_g, p)
        if neg_g in table:
            M = lo + i * m + table[neg_g]
            if lo <= M <= hi:
                cands.append(M)
        cur_g = ec_add(cur_g, G, a, p)
    return cands

def exact_curve_order(a, b, p, rng):
    # Mestre-Shanks: pick random points on E (and twist if needed) until unique order in Hasse interval
    H = math.isqrt(4 * p) + 1
    lo, hi = p + 1 - H, p + 1 + H
    cands = None
    for _ in range(12):
        # Find random point on E
        for _ in range(100):
            x = rng.randrange(0, p)
            rhs = (x * x * x + a * x + b) % p
            y = tonelli_sqrt(rhs, p)
            if y is not None:
                P = (x, y)
                break
        else:
            continue
        if cands is None:
            cands = point_order_in_hasse(P, a, p)
        else:
            cands = [M for M in cands if ec_mul(M, P, a, p) is None]
        if len(cands) == 1:
            return cands[0]
    # Fallback: check quadratic twist if multiple candidates remain
    d = 2
    while pow(d, (p - 1) // 2, p) != p - 1:
        d += 1
    a_tw = (a * d * d) % p
    b_tw = (b * d * d * d) % p
    for _ in range(12):
        for _ in range(100):
            x = rng.randrange(0, p)
            rhs = (x * x * x + a_tw * x + b_tw) % p
            y = tonelli_sqrt(rhs, p)
            if y is not None:
                Q = (x, y)
                break
        else:
            continue
        cands = [M for M in cands if ec_mul(2 * (p + 1) - M, Q, a_tw, p) is None]
        if len(cands) == 1:
            return cands[0]
    return cands[0]

def largest_prime_factor(n):
    lpf = 1
    while n % 2 == 0:
        lpf = 2; n //= 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            lpf = d
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        lpf = n
    return lpf

def wilson_ci(k, n, z=1.959963984540054):
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return max(0.0, center - half), min(1.0, center + half)

# Exact Dickman rho(u) values specified in criteria
DICKMAN = {2.0: 0.30685, 2.5: 0.13032, 3.0: 0.04861}
U_LIST = [2.0, 2.5, 3.0]

PRIMES_24 = pick_primes(24, 20)
PRIMES_28 = pick_primes(28, 20)
ALL_PRIMES = PRIMES_24 + PRIMES_28
assert len(ALL_PRIMES) == 40

rng = random.Random(272001)
CURVES_PER_PRIME = 200
smooth_counts = {u: 0 for u in U_LIST}
total_curves = 0

for r in ALL_PRIMES:
    B_map = {u: int(r ** (1.0 / u)) for u in U_LIST}
    done = 0
    while done < CURVES_PER_PRIME:
        a = rng.randrange(0, r)
        b = rng.randrange(0, r)
        if (4 * a * a * a + 27 * b * b) % r == 0:
            continue
        ord_E = exact_curve_order(a, b, r, rng)
        lpf = largest_prime_factor(ord_E)
        for u in U_LIST:
            if lpf <= B_map[u]:
                smooth_counts[u] += 1
        done += 1
        total_curves += 1

assert total_curves == 8000

u_stats = {}
covered_and_within_25 = 0
any_refute = False

for u in U_LIST:
    k = smooth_counts[u]
    emp = k / total_curves
    rho_u = DICKMAN[u]
    ratio = emp / rho_u
    ci_lo, ci_hi = wilson_ci(k, total_curves)
    in_25 = (0.75 <= ratio <= 1.25)
    ci_covers = (ci_lo <= rho_u <= ci_hi)
    if in_25 and ci_covers:
        covered_and_within_25 += 1
    if (abs(ratio - 1.0) > 0.40) and not ci_covers:
        any_refute = True
    u_stats[str(u)] = {
        "smooth_count": k,
        "empirical_prob": round(emp, 6),
        "dickman_rho": rho_u,
        "ratio_emp_to_rho": round(ratio, 5),
        "wilson95": [round(ci_lo, 6), round(ci_hi, 6)],
        "within_25pct": in_25,
        "ci_covers_rho": ci_covers,
    }

if any_refute:
    outcome = "refutes"
elif covered_and_within_25 >= 2:
    outcome = "supports"
else:
    outcome = "inconclusive"

dt = time.time() - t0
result = {
    "task": "T-2720",
    "outcome": outcome,
    "n_primes": len(ALL_PRIMES),
    "n_primes_24bit": len(PRIMES_24),
    "n_primes_28bit": len(PRIMES_28),
    "curves_per_prime": CURVES_PER_PRIME,
    "total_curves": total_curves,
    "u_stats": u_stats,
    "covered_and_within_25pct_count": covered_and_within_25,
    "runtime_s": round(dt, 3),
    "no_sub_sqrt_claim": True,
}
print("ECDLP_RESULT_JSON:" + json.dumps(result))
