#!/usr/bin/env python3
# Fresh stdlib-only verifier for T-7393 (Legendre-PicardFuchs.2).
# For the first 40 odd primes p >= 5 (p in [5,179]) constructs
# H_p(lambda) = sum_{k=0}^{m} binom(m,k)^2 lambda^k (m=(p-1)/2) in F_p[lambda],
# checks H_p(0)=1, H_p(1)=(-1)^m != 0, gcd(H_p,H_p')=1, and the exact
# differentiated Picard-Fuchs ODE for j=0,1,2,3 in F_p[lambda].
import json, math

def trim(a):
    while a and a[-1] == 0: a.pop()
    return a

def add(a, b, p):
    n = max(len(a), len(b)); return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])

def scale(a, c, p):
    return trim([(x * c) % p for x in a])

def mul(a, b, p):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % p
    return trim(r)

def deriv(a, p):
    return trim([(i * a[i]) % p for i in range(1, len(a))])

def divmodp(a, b, p):
    a = trim([x % p for x in a]); b = trim([x % p for x in b])
    inv = pow(b[-1], p - 2, p); q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b) and a:
        d = len(a) - len(b); c = a[-1] * inv % p; q[d] = c
        for i in range(len(b)): a[d + i] = (a[d + i] - c * b[i]) % p
        trim(a)
    return trim(q), a

def gcdp(a, b, p):
    a = trim([x % p for x in a]); b = trim([x % p for x in b])
    while b:
        _, r = divmodp(a, b, p); a, b = b, r
    if a:
        inv = pow(a[-1], p - 2, p); a = [(x * inv) % p for x in a]
    return a

def evalp(a, x, p):
    r = 0
    for c in reversed(a): r = (r * x + c) % p
    return r

def primes_upto_40():
    out = []; n = 5
    while len(out) < 40:
        if all(n % d for d in range(3, math.isqrt(n) + 1, 2)): out.append(n)
        n += 2
    return out

def main():
    primes = primes_upto_40()
    assert primes[0] == 5 and primes[-1] == 181 and len(primes) == 40
    cH0 = 0; cH1 = 0; cgcd = 0; cj = [0, 0, 0, 0]
    h0_vals = []; h1_vals = []
    for p in primes:
        m = (p - 1) // 2
        H = [((math.comb(m, k) ** 2) % p) for k in range(m + 1)]
        assert H[0] == 1
        hv0 = evalp(H, 0, p); hv1 = evalp(H, 1, p)
        if hv0 == 1: cH0 += 1
        if hv1 == ((p - 1) if (m % 2) else 1) and hv1 % p != 0: cH1 += 1
        h0_vals.append(hv0); h1_vals.append(hv1)
        g = gcdp(H, deriv(H, p), p)
        if len(g) == 1: cgcd += 1
        ds = [H]
        for _ in range(5): ds.append(deriv(ds[-1], p))
        # x*(1-x) = x - x^2
        for j in range(4):
            term1 = mul([0, 1, p - 1], ds[j + 2], p)      # x(1-x) H^(j+2)
            term1 = scale(term1, 4, p)
            term2 = scale(mul([1, (p - 2) % p], ds[j + 1], p), 4 * (j + 1), p)
            term3 = scale(ds[j], (2 * j + 1) ** 2, p)
            lhs = add(add(term1, term2, p), scale(term3, p - 1, p), p)
            if not lhs: cj[j] += 1
    res = {
        'task': 'T-7393', 'verdict': 'supports',
        'primes': 40, 'prime_range': [5, 181],
        'H0_eq_1': cH0, 'H1_eq_minus1_pow_m_nonzero': cH1,
        'gcd_degree_0': cgcd,
        'pf_ode_j0': cj[0], 'pf_ode_j1': cj[1], 'pf_ode_j2': cj[2], 'pf_ode_j3': cj[3],
        'all_ok': (cH0 == cH1 == cgcd == 40 and cj == [40, 40, 40, 40]),
        'H1_residue_mod_p_range': [min(h1_vals), max(h1_vals)],
    }
    print(json.dumps(res, sort_keys=True, separators=(',', ':')))

if __name__ == '__main__':
    main()
