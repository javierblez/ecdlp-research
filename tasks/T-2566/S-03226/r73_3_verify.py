#!/usr/bin/env python3
"""
R73.3 pure-Python stdlib verifier: Blind real-EC full Pohlig-Hellman
(prime-power lifting + BSGS per prime subgroup + CRT recombination) on two
certified composite-order elliptic curves (26-bit & 32-bit group orders with
nontrivial prime-power factors and a large prime subgroup r_max).
Solves and independently certifies [n]P == Q for 20 blind targets across the
full cyclic subgroup <P>, measuring exact EC ops vs sqrt(r_max) and sqrt(N).
No sub-sqrt(r_max) general claim.
"""
import json
import math
import random
import statistics


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13):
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


def factorize(n):
    fac = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        while n % p == 0:
            fac[p] = fac.get(p, 0) + 1
            n //= p
    d = 37
    while d <= 10000 and d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 2
    if n > 1:
        if is_prime(n):
            fac[n] = fac.get(n, 0) + 1
        else:
            # Pollard rho
            def rho(m):
                for c in range(1, 20):
                    x, y, g = 2, 2, 1
                    while g == 1:
                        x = (x * x + c) % m
                        y = (y * y + c) % m
                        y = (y * y + c) % m
                        g = math.gcd(abs(x - y), m)
                    if g != m:
                        return g
                return m
            stack = [n]
            while stack:
                cur = stack.pop()
                if cur == 1:
                    continue
                if is_prime(cur):
                    fac[cur] = fac.get(cur, 0) + 1
                else:
                    f = rho(cur)
                    stack.append(f)
                    stack.append(cur // f)
    return sorted(fac.items())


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


def ec_add(P, Q, a, p):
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


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def bsgs_prime_order(P, Q, ord_p, a, p):
    """Exact BSGS in prime-order subgroup <P> of order ord_p; returns (d, ec_ops)."""
    m = math.isqrt(ord_p) + 1
    table = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    step = ec_neg(ec_mul(m, P, a, p), p)
    cur = Q
    for i in range(m + 1):
        if cur in table:
            d = (i * m + table[cur]) % ord_p
            return d, ops
        cur = ec_add(cur, step, a, p)
        ops += 1
    raise RuntimeError("BSGS failed")


def exact_point_order(P, N_mult, a, p):
    """Exact order of P dividing N_mult."""
    assert ec_mul(N_mult, P, a, p) is None
    ord_P = N_mult
    for q, _ in factorize(N_mult):
        while ord_P % q == 0 and ec_mul(ord_P // q, P, a, p) is None:
            ord_P //= q
    return ord_P


def ec_order_bsgs(a, b, p, rng):
    lo = max(1, p + 1 - int(2 * math.isqrt(p)) - 2)
    hi = p + 1 + int(2 * math.isqrt(p)) + 2
    width = hi - lo + 1
    m = math.isqrt(width) + 1
    cands = None
    for _ in range(10):
        while True:
            x = rng.randrange(p)
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        table = {}
        cur = None
        for j in range(m):
            if cur not in table:
                table[cur] = j
            cur = ec_add(cur, P, a, p)
        step = ec_mul(m, P, a, p)
        cur = ec_mul(lo, P, a, p)
        hits = set()
        for i in range((width // m) + 2):
            if cur in table:
                val = lo + i * m - table[cur]
                if lo <= val <= hi and ec_mul(val, P, a, p) is None:
                    hits.add(val)
            cur = ec_add(cur, step, a, p)
        cands = hits if cands is None else (cands & hits)
        if len(cands) == 1:
            return next(iter(cands)), P
    raise RuntimeError("order BSGS failed")


def find_composite_curve(bits, max_rmax, min_rmax, seed):
    """Find certified curve with cyclic point P whose exact order N has a prime-power factor (e>=2) and r_max in [min_rmax, max_rmax]."""
    rng = random.Random(seed)
    p = (1 << (bits - 1)) + 3
    while True:
        if is_prime(p):
            for b in range(1, 25):
                a = 3
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                N, P0 = ec_order_bsgs(a, b, p, rng)
                ord_P = exact_point_order(P0, N, a, p)
                fac = factorize(ord_P)
                r_max = max(q for q, _ in fac)
                has_pp = any(e >= 2 for _, e in fac)
                if has_pp and min_rmax <= r_max <= max_rmax and len(fac) >= 3:
                    return {"p": p, "a": a, "b": b, "N": ord_P, "P": P0, "fac": fac, "r_max": r_max}
        p += 2


def solve_pohlig_hellman(P, Q, N, fac, a, p):
    """Full blind Pohlig-Hellman: prime-power lifting + BSGS + CRT. Returns (n, total_ops)."""
    residues = []
    moduli = []
    total_ops = 0
    for q, e in fac:
        qe = q ** e
        # Subgroup generator P_base of order q
        P_base = ec_mul(N // q, P, a, p)
        x_k = 0
        for k in range(e):
            # Target: [N / q^(k+1)] (Q - [x_k]P) = [d_k] P_base
            R = ec_add(Q, ec_neg(ec_mul(x_k, P, a, p), p), a, p)
            T = ec_mul(N // (q ** (k + 1)), R, a, p)
            d_k, ops = bsgs_prime_order(P_base, T, q, a, p)
            total_ops += ops
            x_k += d_k * (q ** k)
        residues.append(x_k)
        moduli.append(qe)

    # Exact CRT recombination
    n_acc, m_acc = 0, 1
    for res, mod in zip(residues, moduli):
        inv = pow(m_acc, -1, mod)
        k = ((res - n_acc) * inv) % mod
        n_acc += m_acc * k
        m_acc *= mod
    assert m_acc == N
    return n_acc % N, total_ops


def main():
    c26 = find_composite_curve(26, max_rmax=1 << 17, min_rmax=1 << 12, seed=7326)
    c32 = find_composite_curve(32, max_rmax=1 << 19, min_rmax=1 << 14, seed=7332)
    curves = [("comp-26b", c26), ("comp-32b", c32)]
    n_targets = 10  # 20 blind full Pohlig-Hellman solves total

    results = []
    total_certs = 0
    for cname, cv in curves:
        p, a, N, P, fac, r_max = cv["p"], cv["a"], cv["N"], cv["P"], cv["fac"], cv["r_max"]
        ops_list = []
        for idx in range(n_targets):
            rng = random.Random(73300 + idx + (0 if cname == "comp-26b" else 100))
            secret = rng.randrange(2, N - 1)
            Q = ec_mul(secret, P, a, p)
            n_rec, ops = solve_pohlig_hellman(P, Q, N, fac, a, p)
            assert n_rec == secret and ec_mul(n_rec, P, a, p) == Q
            ops_list.append(ops)
            total_certs += 1
        mean_ops = statistics.mean(ops_list)
        results.append({
            "curve": cname,
            "p": p,
            "order_N": N,
            "N_bits": N.bit_length(),
            "r_max": r_max,
            "r_max_bits": r_max.bit_length(),
            "factorization": fac,
            "targets": n_targets,
            "mean_bsgs_ops": round(mean_ops, 1),
            "ops_over_sqrt_rmax": round(mean_ops / math.sqrt(r_max), 4),
            "ops_over_sqrt_N": round(mean_ops / math.sqrt(N), 5),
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
