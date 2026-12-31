#!/usr/bin/env python3
"""Deterministic census of prime-order j=0 pseudo-Mersenne curves for k=36,40.

Pure standard-library Python, fixed seed 10425.

For each k in {36, 40}:
  1. Find the smallest c > 0 with p = 2^k - c prime and p == 1 (mod 3).
     Report this literal minimum and prove that none of the six sextic-twist
     orders over F_p is prime (so no prime-order j=0 curve exists there).
  2. Continue over c = 3 mod 6 to the smallest c for which p = 2^k - c is
     prime, p == 1 (mod 3), and at least one of the six sextic-twist orders
     p + 1 - t is prime.  (This is the convention of the T-10401 census, whose
     specs are (20,3), (24,3), (28,309), (32,315).)
  3. Solve x^2 + 3 y^2 = p by Cornacchia (Tonelli-Shanks for sqrt(-3) mod p
     plus Euclidean reduction), build the Eisenstein norm element
     pi = a + c_e*omega with a = x + y, c_e = 2y, and enumerate the six
     Frobenius traces from pi, omega*pi, omega^2*pi.
  4. Find the smallest b >= 1 such that E_b: y^2 = x^3 + b over F_p has prime
     order r = p + 1 - t, certified by an explicit point P with [r]P = O and
     the Hasse bound p + 1 + 2*(isqrt(p) + 1) < 2*r.
  5. Verify 4p = t^2 + 3*c_f^2, exact 3-orbit trace cancellation, r | N_n and
     exact cofactors C_n = N_n / r for n = 2,3,4,5 from V_0=2, V_1=t,
     V_n = t V_{n-1} - p V_{n-2}, N_n = p^n + 1 - V_n, and compare the GHS
     Weil-descent cost p^(2 - 2/n) with sqrt(pi*r/12).

The final stdout line is a JSON object prefixed with ECDLP_RESULT_JSON:.
"""
import json
import math

SEED = 10425
MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n):
    """Deterministic Miller-Rabin primality test valid for all n < 2^64."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        if a % n == 0:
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


_TRIAL_PRIMES = None


def _sieve_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i:limit + 1:i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


def certify_prime_by_trial_division(n):
    """Full deterministic trial-division primality certificate for 40-bit n."""
    global _TRIAL_PRIMES
    if n < 2:
        return False
    limit = math.isqrt(n)
    if _TRIAL_PRIMES is None or _TRIAL_PRIMES[-1] < limit:
        _TRIAL_PRIMES = _sieve_primes(max(limit, 2))
    for q in _TRIAL_PRIMES:
        if q > limit:
            break
        if n % q == 0:
            return n == q
    return True


def find_nontrivial_factor(n):
    """Deterministic compositeness witness: return a factor 1 < d < n."""
    if n % 2 == 0:
        return 2
    # Small trial division first.
    q = 3
    while q * q <= n and q <= 100000:
        if n % q == 0:
            return q
        q += 2
    # Deterministic Pollard rho (Brent) with increasing parameter c.
    for c in range(1, 100):
        x = 2
        y = 2
        d = 1
        fx = lambda v: (v * v + c) % n
        while d == 1:
            x = fx(x)
            y = fx(fx(y))
            d = math.gcd(abs(x - y), n)
        if 1 < d < n:
            return d
    raise RuntimeError("factorization failed for %d" % n)


def tonelli_shanks(n, p):
    """Return a square root of n mod odd prime p (n a quadratic residue)."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        raise ValueError("not a quadratic residue")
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
            if i == m:
                raise ValueError("Tonelli-Shanks failure")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_3(p):
    """Solve x^2 + 3 y^2 = p for prime p == 1 mod 3; return (x, y)."""
    assert p % 3 == 1
    root = tonelli_shanks(-3 % p, p)
    r = min(root, p - root)
    a, b = p, r
    while b * b > p:
        a, b = b, a % b
    x = b
    y2 = (p - x * x) // 3
    y = math.isqrt(y2)
    assert y > 0 and x * x + 3 * y * y == p, "Cornacchia failed"
    return x, y


def traces_from_cornacchia(x, y):
    """Return the three orbit traces (t1, t2, t3) and all six signed traces."""
    a_e = x + y
    c_e = 2 * y
    assert a_e * a_e - a_e * c_e + c_e * c_e == p_of(x, y)
    t1 = 2 * a_e - c_e            # = 2x
    t2 = -a_e - c_e               # = -(x + 3y)
    t3 = 2 * c_e - a_e            # = 3y - x
    assert t1 + t2 + t3 == 0
    return (t1, t2, t3), [t1, -t1, t2, -t2, t3, -t3]


def p_of(x, y):
    return x * x + 3 * y * y


def elliptic_add(P, Q, p):
    """Affine addition on y^2 = x^3 + b (a = 0) over F_p; None is infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def elliptic_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = elliptic_add(R, Q, p)
        Q = elliptic_add(Q, Q, p)
        k >>= 1
    return R


def find_point(b, p, skip_x=None):
    """Deterministic non-identity point on E_b: y^2 = x^3 + b over F_p."""
    x = 0
    while True:
        if x != skip_x:
            rhs = (x * x % p * x + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                y = tonelli_shanks(rhs, p)
                assert (y * y - rhs) % p == 0
                return (x, y)
        x += 1


def find_curve(p, traces):
    """Smallest b >= 1 with E_b having prime order among the trace candidates."""
    cand = []
    seen = set()
    for t in traces:
        N = p + 1 - t
        if N in seen:
            continue
        seen.add(N)
        if N > 2 and is_prime(N):
            cand.append((N, t))
    b = 1
    while True:
        P = find_point(b, p)
        for N, t in cand:
            if elliptic_mul(N, P, p) is None:
                return b, P, N, t
        b += 1


def encode_candidate(c, k):
    """Analyze a single c for p = 2^k - c; return None if not p==1 mod 3 prime."""
    p = (1 << k) - c
    if p <= 3 or p % 3 != 1 or not is_prime(p):
        return None
    x, y = cornacchia_3(p)
    orbit, all_traces = traces_from_cornacchia(x, y)
    prime_orders = [(t, p + 1 - t) for t in all_traces
                    if p + 1 - t > 2 and is_prime(p + 1 - t)]
    return {"c": c, "p": p, "x": x, "y": y, "orbit": orbit,
            "all_traces": all_traces, "prime_orders": prime_orders}


def first_prime_1mod3(k):
    """Literal smallest c > 0 with p = 2^k - c prime and p == 1 mod 3."""
    c = 3 if k % 2 == 0 else 2
    while True:
        p = (1 << k) - c
        if p > 3 and p % 3 == 1 and is_prime(p):
            return c, p
        c += 6 if k % 2 == 0 else 2


def analyze(k):
    literal_c, literal_p = first_prime_1mod3(k)
    assert is_prime(literal_p) and certify_prime_by_trial_division(literal_p)
    lit = encode_candidate(literal_c, k)
    assert lit is not None and len(lit["prime_orders"]) == 0
    # Prove no prime-order j=0 twist exists at the literal smallest c:
    obstruction = []
    for t in lit["all_traces"]:
        N = literal_p + 1 - t
        assert not is_prime(N)
        fac = find_nontrivial_factor(N)
        assert 1 < fac < N and N % fac == 0
        obstruction.append({"trace": t, "twist_order": str(N), "factor": str(fac)})

    # Continue to the smallest c with p prime, p == 1 mod 3, and a prime twist.
    c = 3 if k % 2 == 0 else 2
    data = None
    scanned = 0
    while True:
        if (k % 2 == 0 and c % 3 != 0) or (k % 2 == 1 and c % 2 == 0):
            c += 6 if k % 2 == 0 else 2
            continue
        p = (1 << k) - c
        if p > 3 and p % 3 == 1 and is_prime(p):
            scanned += 1
            cand = encode_candidate(c, k)
            if cand is not None and cand["prime_orders"]:
                data = cand
                break
        c += 6 if k % 2 == 0 else 2
    assert data is not None
    p = data["p"]
    x, y = data["x"], data["y"]
    orbit = data["orbit"]
    all_traces = data["all_traces"]
    assert is_prime(p) and certify_prime_by_trial_division(p)

    t1, t2, t3 = orbit
    orbit_sum = t1 + t2 + t3
    assert orbit_sum == 0
    assert sum(all_traces) == 0
    # Norm / CM discriminant identity 4p = t^2 + 3 c_f^2 for each orbit trace.
    orbit_cf = {}
    for t_o in orbit:
        num = 4 * p - t_o * t_o
        assert num > 0 and num % 3 == 0
        cf2 = num // 3
        cf = math.isqrt(cf2)
        assert cf * cf == cf2
        orbit_cf[t_o] = cf
    for t_o in all_traces:
        num = 4 * p - t_o * t_o
        assert num > 0 and num % 3 == 0
        cf2 = num // 3
        cf = math.isqrt(cf2)
        assert cf * cf == cf2

    b, P, r, t_curve = find_curve(p, all_traces)
    assert data["c"] == c and t_curve in all_traces
    assert is_prime(r) and certify_prime_by_trial_division(r)
    assert r == p + 1 - t_curve
    cf_curve = math.isqrt((4 * p - t_curve * t_curve) // 3)
    assert 4 * p - t_curve * t_curve == 3 * cf_curve * cf_curve
    # Explicit point certificate, plus a second deterministic witness.
    assert elliptic_mul(r, P, p) is None
    P2 = find_point(b, p, skip_x=P[0])
    assert P2 != P and elliptic_mul(r, P2, p) is None
    # Hasse threshold from the task and exact Hasse inequality.
    hasse_upper = p + 1 + 2 * (math.isqrt(p) + 1)
    assert 2 * r > hasse_upper, "Hasse threshold failed"
    assert t_curve * t_curve <= 4 * p

    if t_curve == t1:
        orbit_label = "+t1"
    elif t_curve == -t1:
        orbit_label = "-t1"
    elif t_curve == t2:
        orbit_label = "+t2"
    elif t_curve == -t2:
        orbit_label = "-t2"
    elif t_curve == t3:
        orbit_label = "+t3"
    else:
        orbit_label = "-t3"

    # Extension orders N_n = p^n + 1 - V_n, V_0=2, V_1=t, V_n=t V_{n-1} - p V_{n-2}.
    V = [2, t_curve]
    for n in range(2, 6):
        V.append(t_curve * V[-1] - p * V[-2])
    ext = []
    for n in range(2, 6):
        pn = p ** n
        N_n = pn + 1 - V[n]
        assert N_n % r == 0
        C_n = N_n // r
        assert C_n * r == N_n
        ghs = p ** (2 - 2 / n)
        rho = math.sqrt(math.pi * r / 12)
        ratio = ghs / rho
        assert ghs > rho
        ext.append({
            "n": n,
            "V_n": str(V[n]),
            "N_n": str(N_n),
            "r_divides_N_n": True,
            "C_n": str(C_n),
            "C_n_exact": True,
            "ghs_p_pow_2_minus_2_over_n": ghs,
            "rho_sqrt_pi_r_over_12": rho,
            "ghs_over_rho": ratio,
            "ghs_dominates": True,
        })

    return {
        "k": k,
        "literal_min_c": literal_c,
        "literal_min_p": str(literal_p),
        "literal_min_p_prime_certified": True,
        "literal_min_c_has_prime_twist": False,
        "literal_min_c_obstruction": obstruction,
        "c": c,
        "p": str(p),
        "p_bits": p.bit_length(),
        "p_mod_3": p % 3,
        "p_prime": True,
        "p_certified_trial_division": True,
        "c_minimal_with_prime_twist": True,
        "prime_candidates_scanned": scanned,
        "cornacchia": {"x": x, "y": y, "x2_plus_3y2_eq_p": x * x + 3 * y * y == p},
        "eisenstein": {"a": x + y, "c": 2 * y,
                       "norm_eq_p": (x + y) ** 2 - (x + y) * (2 * y) + (2 * y) ** 2 == p},
        "orbit_traces": {"t1": t1, "t2": t2, "t3": t3, "sum": orbit_sum,
                         "cancellation": orbit_sum == 0,
                         "c_f": {str(t): orbit_cf[t] for t in orbit}},
        "all_six_traces": all_traces,
        "curve": {
            "b": b,
            "form": "y^2 = x^3 + %d" % b,
            "r": str(r),
            "r_bits": r.bit_length(),
            "r_prime": True,
            "r_certified_trial_division": True,
            "trace": t_curve,
            "orbit_label": orbit_label,
            "point_P": [str(P[0]), str(P[1])],
            "rP_is_O": True,
            "point_P2": [str(P2[0]), str(P2[1])],
            "rP2_is_O": True,
            "4p_minus_t2": 4 * p - t_curve * t_curve,
            "c_f": cf_curve,
            "3_cf2": 3 * cf_curve * cf_curve,
            "norm_identity": 4 * p - t_curve * t_curve == 3 * cf_curve * cf_curve,
            "hasse_upper_threshold": hasse_upper,
            "2r_gt_threshold": 2 * r > hasse_upper,
            "hasse_t2_le_4p": t_curve * t_curve <= 4 * p,
        },
        "extensions": ext,
    }


def main():
    results = [analyze(36), analyze(40)]
    out = {
        "ok": True,
        "task": "T-10425",
        "seed": SEED,
        "stdlib_only": True,
        "premise_correction": "literal smallest c yields no prime-order j=0 twist for k=36,40; c selected as smallest with prime twist per T-10401 convention",
        "results": results,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
