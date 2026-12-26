#!/usr/bin/env python3
"""T-9599: m=3 Legendre bias of neighbor-product x-coordinates.

For prime-order curves E/F_p: y^2 = x^3 + a*x + b with a in {1,2,3,5},
sample uniform k in [2, r-2] (r = #E prime) and compute
    chi(k) = legendre( x((k+1)P) * x((k-1)P) mod p ).
Report conditional means/z for k mod 3 and test |mu| <= 4/sqrt(N_c).
Also verifies chi(k)=chi(-k) and the algebraic neighbor identity.
Deterministic via random.seed(9599). Prints ECDLP_RESULT_JSON on last line.
"""
import json, math, random, sys, time

N_SAMPLES = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
PAIR_CHECK = 1000
SEED = 9599
AS = (1, 2, 3, 5)


def inv(x, p):
    return pow(x % p, p - 2, p)


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def mul(k, P, p, a):
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = add(R, Q, p, a)
        Q = add(Q, Q, p, a)
        k >>= 1
    return R


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(n, p):
    # p odd prime; Tonelli-Shanks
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def find_point(p, a, b, start_x=2):
    x = start_x
    while x < p:
        f = (x * x % p * x + a * x + b) % p
        if f != 0 and pow(f, (p - 1) // 2, p) == 1:
            y = sqrt_mod(f, p)
            if y is not None:
                return (x, y)
        x += 1
    raise RuntimeError("no point")


def bsgs_a_p(p, a, base, R, B):
    """Find a_p in [-B,B] with a_p*base = R by BSGS over [0,2B]."""
    R2 = add(R, mul(B, base, p, a), p, a)
    m = math.isqrt(2 * B) + 1
    baby = {None: 0}
    pt = None
    for j in range(1, m):
        pt = base if pt is None else add(pt, base, p, a)
        baby[pt] = j
    step = mul(m, base, p, a)
    Q = R2
    for i in range(m):
        if Q in baby:
            cand = i * m + baby[Q]
            if cand <= 2 * B:
                return cand - B
        Q = add(Q, neg(step, p), p, a)
    return None


def count_order(p, a, b):
    """Return (#E, trace a_p, point P) using Frobenius + baby-step giant-step.

    The Frobenius endomorphism satisfies phi^2 - a_p phi + p = 0, so
    a_p * phi(P) = phi^2(P) + p*P.  The trace lies in [-2*sqrt(p), 2*sqrt(p)]
    and is recovered by BSGS over that short interval (O(p^{1/4}) work).
    If #E is prime and P is non-identity, primality of the candidate certifies
    the order (then P is a generator).
    """
    P = find_point(p, a, b)
    base = mul(p, P, p, a)          # phi(P)
    if base is None:
        raise RuntimeError("Frobenius is identity")
    R = add(mul(p * p, P, p, a), mul(p, P, p, a), p, a)  # phi^2(P)+pP
    B = 2 * math.isqrt(p)
    a_p = bsgs_a_p(p, a, base, R, B)
    if a_p is None:
        raise RuntimeError("BSGS trace failed")
    N = p + 1 - a_p
    if N <= 0:
        raise RuntimeError("bad order")
    if mul(N, P, p, a) is not None:
        raise RuntimeError("candidate order does not annihilate P")
    return N, a_p, P


def next_prime(n):
    n = max(n, 3)
    if n % 2 == 0:
        n += 1
    while not is_prime(n):
        n += 2
    return n


def find_curve(a, p_target):
    """Find b such that #E is prime, near p_target."""
    p = next_prime(p_target)
    b = 0
    tries = 0
    while tries < 5000:
        if (4 * a * a * a + 27 * b * b) % p != 0:
            try:
                N, a_p, P = count_order(p, a, b)
            except Exception:
                b += 1
                tries += 1
                continue
            if is_prime(N) and N != p:
                # verify a second point gives the same trace
                P2 = find_point(p, a, b, start_x=P[0] + 1)
                base2 = mul(p, P2, p, a)
                R2 = add(mul(p * p, P2, p, a), mul(p, P2, p, a), p, a)
                B2 = 2 * math.isqrt(p)
                a_p2 = bsgs_a_p(p, a, base2, R2, B2)
                if a_p2 == a_p:
                    return p, a, b, N, P
        b += 1
        tries += 1
    raise RuntimeError("no curve found")


def build_tables(r, P, p, a):
    m = math.isqrt(r) + 1
    # A[i] = i*(m*P) (giant steps), B[j] = j*P (baby steps)
    step = mul(m, P, p, a)
    A = [None] * m
    pt = None
    for i in range(m):
        A[i] = pt
        pt = step if pt is None else add(pt, step, p, a)
    B = [None] * m
    pt = None
    for j in range(m):
        B[j] = pt
        pt = P if pt is None else add(pt, P, p, a)
    return m, A, B


def mul_bsgs(k, m, A, B, p, a):
    return add(A[k // m], B[k % m], p, a)


def chi_of_x(x, p):
    if x % p == 0:
        return 0
    v = pow(x % p, (p - 1) // 2, p)
    return 1 if v == 1 else (-1 if v == p - 1 else 0)


def chi_for_k(k, m, A, B, p, a):
    xp1 = mul_bsgs(k + 1, m, A, B, p, a)
    xm1 = mul_bsgs(k - 1, m, A, B, p, a)
    if xp1 is None or xm1 is None:
        return None, None, None
    x1, x2 = xp1[0], xm1[0]
    prod = (x1 * x2) % p
    return chi_of_x(prod, p), x1, x2


def main():
    random.seed(SEED)
    curves = []
    t0 = time.time()
    for a in AS:
        for p_target in (2**24 + a * 12345, 2**25 + a * 54321):
            p, aa, b, r, P = find_curve(a, p_target)
            curves.append({"p": p, "a": aa, "b": b, "r": r, "P": P})
    assert len(curves) == 8

    results = {"seed": SEED, "n_samples": N_SAMPLES, "pair_check": PAIR_CHECK,
               "curves": [], "all_cells_pass": True, "chi_neg_k_violations": 0,
               "identity_violations": 0, "identity_checked": 0, "pair_checked": 0,
               "total_excluded": 0, "elapsed_s": 0.0}

    for idx, c in enumerate(curves):
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        m, A, B = build_tables(r, P, p, a)
        counts = {0: [0, 0], 1: [0, 0], 2: [0, 0]}  # class -> [sum_chi, n]
        excluded = 0
        for _ in range(N_SAMPLES):
            k = random.randrange(2, r - 1)  # 2 .. r-2 inclusive
            chi, x1, x2 = chi_for_k(k, m, A, B, p, a)
            if chi == 0:
                excluded += 1
                continue
            cc = k % 3
            counts[cc][0] += chi
            counts[cc][1] += 1
        cells = []
        for cc in (0, 1, 2):
            s, n = counts[cc]
            mu = s / n if n else 0.0
            z = mu * math.sqrt(n) if n else 0.0
            ok = abs(mu) <= 4.0 / math.sqrt(n) if n else False
            if not ok:
                results["all_cells_pass"] = False
            cells.append({"class_mod_3": cc, "N": n, "mu": mu, "z": z,
                          "pass_4_over_sqrtN": ok})
        # chi(k) = chi(-k) on PAIR_CHECK points
        pair_bad = 0
        for _ in range(PAIR_CHECK):
            k = random.randrange(2, r - 1)
            chi_k, _, _ = chi_for_k(k, m, A, B, p, a)
            chi_nk, _, _ = chi_for_k(r - k, m, A, B, p, a)
            if chi_k != chi_nk:
                pair_bad += 1
        # algebraic neighbor identity on PAIR_CHECK points
        id_bad = 0
        id_checked = 0
        xP, yP = P
        for _ in range(PAIR_CHECK):
            k = random.randrange(2, r - 1)
            xkP = mul_bsgs(k, m, A, B, p, a)
            if xkP is None:
                continue
            xk = xkP[0]
            den = (xk - xP) % p
            if den == 0:
                continue
            xkp1 = mul_bsgs(k + 1, m, A, B, p, a)[0]
            xkm1 = mul_bsgs(k - 1, m, A, B, p, a)[0]
            lhs = (xkp1 * xkm1) % p
            num = ((xk * xP - a) % p) ** 2 - 4 * b * (xk + xP)
            rhs = num % p * inv(den * den % p, p) % p
            id_checked += 1
            if lhs != rhs:
                id_bad += 1
        results["chi_neg_k_violations"] += pair_bad
        results["identity_violations"] += id_bad
        results["pair_checked"] += PAIR_CHECK
        results["identity_checked"] += id_checked
        results["curves"].append({
            "index": idx, "p": p, "a": a, "b": b, "r": r,
            "P_x": P[0], "P_y": P[1],
            "n_samples": N_SAMPLES, "excluded_zero_products": excluded,
            "cells_m3": cells,
            "overall_mu": sum(v[0] for v in counts.values()) / max(1, sum(v[1] for v in counts.values())),
            "chi_neg_k_violations": pair_bad, "pair_checked": PAIR_CHECK,
            "identity_violations": id_bad, "identity_checked": id_checked,
        })
        results["total_excluded"] += excluded

    results["elapsed_s"] = round(time.time() - t0, 3)
    out = {"ok": True, **{k: v for k, v in results.items() if k != "elapsed_s"}}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()