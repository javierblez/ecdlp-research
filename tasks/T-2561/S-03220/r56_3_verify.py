#!/usr/bin/env python3
"""
R56.3 pure-Python stdlib verifier: Blind real-EC 3-isogeny transport ECDLP
calibration on two certified prime-order j=0 CM curves (20-bit & 24-bit r).
For 20 blind instances (10 per curve):
  1. Transport P, Q on E_b to P' = psi(P), Q' = psi(Q) on E_{-27b}.
  2. Solve [n]P' == Q' blindly on E_{-27b} via Distinguished-Point Pollard-Rho.
  3. Pull back n to E_b and independently certify [n]P == Q AND psi_hat(psi(P)) == [3]P.
Measures exact EC-addition ratios vs sqrt(r). No sub-sqrt(r) claim.
"""
import json
import math
import random
import statistics


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11):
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


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def cornacchia_4p(p):
    x0 = tonelli_shanks(p - 3, p)
    if x0 % 2 == 0:
        x0 = p - x0
    a, b = 2 * p, x0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    c = math.isqrt((4 * p - b * b) // 3)
    assert b * b + 3 * c * c == 4 * p
    return b, c


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def vele_psi(P, b, p):
    if P is None or P[0] == 0:
        return None
    x, y = P
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    return (((x3 + 4 * b) * pow(x2, -1, p)) % p, (y * (x3 - 8 * b) * pow(x3, -1, p)) % p)


def vele_psi_hat(Q, b, p):
    R = vele_psi(Q, (-27 * b) % p, p)
    if R is None:
        return None
    return ((R[0] * pow(9, -1, p)) % p, (R[1] * pow(27, -1, p)) % p)


def find_j0_prime_curve(bits):
    p = (1 << (bits - 1)) + 7
    p -= (p - 1) % 6
    while True:
        if is_prime(p):
            a_c, c_c = cornacchia_4p(p)
            traces = [a_c, -a_c, (a_c + 3 * c_c) // 2, -(a_c + 3 * c_c) // 2, (a_c - 3 * c_c) // 2, -(a_c - 3 * c_c) // 2]
            p_ords = [p + 1 - t for t in traces if is_prime(p + 1 - t)]
            if p_ords:
                for b in range(1, 30):
                    P = None
                    for x in range(1, 200):
                        y = tonelli_shanks((x * x * x + b) % p, p)
                        if y is not None and y != 0:
                            P = (x, y)
                            break
                    if P is None:
                        continue
                    for r in p_ords:
                        if ec_mul(r, P, p) is None:
                            return {"p": p, "b": b, "r": r, "P": P}
        p += 6


def solve_dp_rho(P, Q, p, r, seed, M=16):
    rng = random.Random(seed)
    alphas = [rng.randrange(1, r) for _ in range(M)]
    betas = [rng.randrange(1, r) for _ in range(M)]
    steps = [ec_add(ec_mul(alphas[i], P, p), ec_mul(betas[i], Q, p), p) for i in range(M)]
    dp_mask = (1 << max(2, (r.bit_length() // 2) - 5)) - 1
    table = {}
    evals = 0
    for _ in range(50):
        a0, b0 = rng.randrange(1, r), rng.randrange(1, r)
        pt = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
        ca, cb = a0, b0
        for _ in range(20 * (dp_mask + 1)):
            idx = 0 if pt is None else (pt[0] % M)
            pt = ec_add(pt, steps[idx], p)
            ca = (ca + alphas[idx]) % r
            cb = (cb + betas[idx]) % r
            evals += 1
            if pt is not None and (pt[0] & dp_mask) == 0:
                if pt in table:
                    oa, ob = table[pt]
                    db = (cb - ob) % r
                    if db != 0:
                        n = ((oa - ca) * pow(db, -1, r)) % r
                        if ec_mul(n, P, p) == Q:
                            return n, evals
                    break
                table[pt] = (ca, cb)
    raise RuntimeError("DP rho failed")


def main():
    c20 = find_j0_prime_curve(20)
    c24 = find_j0_prime_curve(24)
    curves = [("j0-20b", c20), ("j0-24b", c24)]
    n_targets = 10  # 20 blind transported solves total

    results = []
    total_certs = 0
    for cname, cv in curves:
        p, b, r, P = cv["p"], cv["b"], cv["r"], cv["P"]
        b_iso = (-27 * b) % p
        P_iso = vele_psi(P, b, p)
        assert (P_iso[1] * P_iso[1] - (P_iso[0] ** 3 + b_iso)) % p == 0
        assert vele_psi_hat(P_iso, b, p) == ec_mul(3, P, p)
        sqr = math.sqrt(r)
        ops = []
        for idx in range(n_targets):
            rng = random.Random(56300 + idx + (0 if cname == "j0-20b" else 100))
            secret = rng.randrange(2, r - 1)
            Q = ec_mul(secret, P, p)
            Q_iso = vele_psi(Q, b, p)
            # Blind solve on isogenous curve E_{-27b}
            n_rec, ev = solve_dp_rho(P_iso, Q_iso, p, r, seed=4000 + idx * 31)
            # Pullback verification on original curve E_b
            assert n_rec == secret and ec_mul(n_rec, P, p) == Q
            assert vele_psi_hat(Q_iso, b, p) == ec_mul(3, Q, p)
            ops.append(ev)
            total_certs += 1
        results.append({
            "curve": cname,
            "p": p,
            "b": b,
            "r": r,
            "r_bits": r.bit_length(),
            "targets": n_targets,
            "mean_ops": round(statistics.mean(ops), 1),
            "mean_ops_over_sqrtr": round(statistics.mean(ops) / sqr, 4),
        })

    out = {
        "ok": True,
        "curves_certified": len(curves),
        "total_certificates_verified": total_certs,
        "results": results,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
