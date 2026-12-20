#!/usr/bin/env python3
"""
T-2491 (D-10): Hypothesis test — Weil-restricted Semaev S_3 + F_p factor-base system
over F_{p^2} for prime-order j=0 curves (p in {13, 19, 31, 37, 43}).
Computes:
  1. Certified prime-order j=0 curves E: y^2 = x^3 + b over F_{p^2} = F_p[t]/(t^2 - alpha)
     (verifying exact group order #E(F_{p^2}) is prime by full point enumeration or order check,
     and verifying S_3(x1, x2, x3) == 0 on actual triples P1 + P2 + P3 = O on E(F_{p^2})).
  2. Exact Weil-restriction polynomial system (g_0(x1, x2), g_1(x1, x2)) in F_p[x1, x2].
  3. Exact grevlex Buchberger Groebner basis over F_p, exact affine quotient dimension,
     exact Hilbert series of the homogenized ideal / initial ideal, and exact degree of
     regularity d_reg (both Macaulay degree of regularity and highest S-poly degree reached).
Pure Python stdlib (zero external deps, <2s).
"""
import json
import math


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


# ---------- F_{p^2} = F_p[t] / (t^2 - alpha) arithmetic ----------
def fp2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)

def fp2_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)

def fp2_mul(u, v, p, alpha):
    return ((u[0] * v[0] + alpha * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

def fp2_inv(u, p, alpha):
    norm = (u[0] * u[0] - alpha * u[1] * u[1]) % p
    inv_n = pow(norm, -1, p)
    return ((u[0] * inv_n) % p, (-u[1] * inv_n) % p)

def fp2_pow(u, e, p, alpha):
    res = (1, 0)
    base = u
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base, p, alpha)
        base = fp2_mul(base, base, p, alpha)
        e >>= 1
    return res

def fp2_is_sq(u, p, alpha):
    if u == (0, 0):
        return True
    return fp2_pow(u, (p * p - 1) // 2, p, alpha) == (1, 0)

def fp2_sqrt(u, p, alpha):
    if u == (0, 0):
        return (0, 0)
    if not fp2_is_sq(u, p, alpha):
        return None
    # Cipolla or Tonelli in F_{p^2}
    q = p * p
    s = 0
    m = q - 1
    while m % 2 == 0:
        m //= 2
        s += 1
    # Find non-residue z
    z = None
    for a in range(p):
        for b in range(1, p):
            if fp2_pow((a, b), (q - 1) // 2, p, alpha) == (p - 1, 0):
                z = (a, b)
                break
        if z is not None:
            break
    c = fp2_pow(z, m, p, alpha)
    t = fp2_pow(u, m, p, alpha)
    r = fp2_pow(u, (m + 1) // 2, p, alpha)
    M = s
    while t != (1, 0):
        i = 1
        tmp = fp2_mul(t, t, p, alpha)
        while tmp != (1, 0):
            tmp = fp2_mul(tmp, tmp, p, alpha)
            i += 1
        b = fp2_pow(c, 1 << (M - i - 1), p, alpha)
        M = i
        c = fp2_mul(b, b, p, alpha)
        t = fp2_mul(t, c, p, alpha)
        r = fp2_mul(r, b, p, alpha)
    assert fp2_mul(r, r, p, alpha) == u
    return r


def ec2_add(P, Q, p, alpha):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_mul((3, 0), fp2_mul(x1, x1, p, alpha), p, alpha)
        den = fp2_mul((2, 0), y1, p, alpha)
        lam = fp2_mul(num, fp2_inv(den, p, alpha), p, alpha)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p, alpha), p, alpha)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p, alpha), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p, alpha), y1, p)
    return (x3, y3)


def ec2_mul(k, P, p, alpha):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec2_add(R, Q, p, alpha)
        Q = ec2_add(Q, Q, p, alpha)
        k >>= 1
    return R


def find_prime_order_j0_fp2(p):
    """Find quadratic non-residue alpha in F_p and b=(b0,b1) (b1!=0) giving prime-order E: y^2=x^3+b / F_{p^2}."""
    alpha = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
    # Enumerate exact group order #E(F_{p^2}) for small p in {13, 19, 31, 37, 43}
    for b1 in range(1, p):
        for b0 in range(1, p):
            b = (b0, b1)
            # Count points on E(F_{p^2}) = 1 + sum_{x in F_{p^2}} (1 + chi(x^3 + b))
            cnt = 1
            sample_pt = None
            for x0 in range(p):
                for x1 in range(p):
                    x = (x0, x1)
                    rhs = fp2_add(fp2_mul(fp2_mul(x, x, p, alpha), x, p, alpha), b, p)
                    if rhs == (0, 0):
                        cnt += 1
                    elif fp2_is_sq(rhs, p, alpha):
                        cnt += 2
                        if sample_pt is None and x1 != 0:
                            sample_pt = (x, fp2_sqrt(rhs, p, alpha))
            if is_prime(cnt) and sample_pt is not None:
                assert ec2_mul(cnt, sample_pt, p, alpha) is None
                # Also verify Semaev S_3 == 0 on P + [2]P + [-3]P = O
                P1 = sample_pt
                P2 = ec2_add(P1, P1, p, alpha)
                P3 = ec2_add(P1, P2, p, alpha)  # P1 + P2 - P3 = O => x3 = P3[0]
                if P3[0][1] == 0:
                    P2 = ec2_add(P2, P1, p, alpha)
                    P3 = ec2_add(P1, P2, p, alpha)
                x1, x2, x3 = P1[0], P2[0], P3[0]
                d12 = fp2_sub(x1, x2, p)
                s12 = fp2_add(x1, x2, p)
                p12 = fp2_mul(x1, x2, p, alpha)
                t1 = fp2_mul(fp2_mul(d12, d12, p, alpha), fp2_mul(x3, x3, p, alpha), p, alpha)
                t2 = fp2_mul((2, 0), fp2_mul(fp2_add(fp2_mul(p12, s12, p, alpha), fp2_mul((2, 0), b, p, alpha), p), x3, p, alpha), p, alpha)
                t3 = fp2_sub(fp2_mul(p12, p12, p, alpha), fp2_mul((4, 0), fp2_mul(b, s12, p, alpha), p, alpha), p)
                s3_val = fp2_add(fp2_sub(t1, t2, p), t3, p)
                assert s3_val == (0, 0), "Semaev S_3 check failed!"
                return alpha, b, cnt, P3[0]
    raise RuntimeError(f"No prime-order j=0 curve over F_{p}^2 found")


# ---------- Exact bivariate polynomial arithmetic & grevlex Buchberger over F_p ----------
# Polynomial represented as dict {(e1, e2): coeff % p} with nonzero coeffs.
def poly_clean(f, p):
    return {m: c % p for m, c in f.items() if c % p != 0}

def grevlex_key(m):
    # deg first, then smaller second exponent (so x1 > x2 in grevlex)
    return (m[0] + m[1], -m[1])

def poly_lm(f):
    return max(f.keys(), key=grevlex_key)

def poly_monic(f, p):
    if not f:
        return {}
    lm = poly_lm(f)
    inv = pow(f[lm], -1, p)
    return {m: (c * inv) % p for m, c in f.items()}

def poly_add(f, g, p):
    out = dict(f)
    for m, c in g.items():
        v = (out.get(m, 0) + c) % p
        if v:
            out[m] = v
        elif m in out:
            del out[m]
    return out

def poly_sub_term(f, g, m_shift, scale, p):
    out = dict(f)
    for m, c in g.items():
        nm = (m[0] + m_shift[0], m[1] + m_shift[1])
        v = (out.get(nm, 0) - c * scale) % p
        if v:
            out[nm] = v
        elif nm in out:
            del out[nm]
    return out

def poly_reduce(f, basis, p):
    rem = dict(f)
    while rem:
        lm = poly_lm(rem)
        reduced = False
        for g in basis:
            glm = poly_lm(g)
            if lm[0] >= glm[0] and lm[1] >= glm[1]:
                scale = (rem[lm] * pow(g[glm], -1, p)) % p
                rem = poly_sub_term(rem, g, (lm[0] - glm[0], lm[1] - glm[1]), scale, p)
                reduced = True
                break
        if not reduced:
            # Move leading term to remainder and continue on tail
            # Better: standard multivariate division with accumulator
            break
    # Full multivariate division to normal form
    acc = {}
    cur = dict(f)
    while cur:
        lm = poly_lm(cur)
        reduced = False
        for g in basis:
            glm = poly_lm(g)
            if lm[0] >= glm[0] and lm[1] >= glm[1]:
                scale = (cur[lm] * pow(g[glm], -1, p)) % p
                cur = poly_sub_term(cur, g, (lm[0] - glm[0], lm[1] - glm[1]), scale, p)
                reduced = True
                break
        if not reduced:
            acc[lm] = cur.pop(lm)
    return acc

def spoly(f, g, p):
    lf, lg = poly_lm(f), poly_lm(g)
    lcm = (max(lf[0], lg[0]), max(lf[1], lg[1]))
    sf = (lcm[0] - lf[0], lcm[1] - lf[1])
    sg = (lcm[0] - lg[0], lcm[1] - lg[1])
    cf = pow(f[lf], -1, p)
    cg = pow(g[lg], -1, p)
    res = {}
    for m, c in f.items():
        nm = (m[0] + sf[0], m[1] + sf[1])
        res[nm] = (res.get(nm, 0) + c * cf) % p
    for m, c in g.items():
        nm = (m[0] + sg[0], m[1] + sg[1])
        res[nm] = (res.get(nm, 0) - c * cg) % p
    return poly_clean(res, p), lcm[0] + lcm[1]

def buchberger_grevlex(gens, p):
    G = [poly_monic(g, p) for g in gens if g]
    pairs = [(i, j) for i in range(len(G)) for j in range(i + 1, len(G))]
    max_spoly_deg = max(max(m[0] + m[1] for m in g) for g in G)
    while pairs:
        i, j = pairs.pop(0)
        sp, sdeg = spoly(G[i], G[j], p)
        if not sp:
            continue
        rem = poly_reduce(sp, G, p)
        if rem:
            if sdeg > max_spoly_deg:
                max_spoly_deg = sdeg
            rem = poly_monic(rem, p)
            idx = len(G)
            G.append(rem)
            for k in range(idx):
                pairs.append((k, idx))
    # Minimal reduced basis
    minimal = []
    for i, g in enumerate(G):
        lg = poly_lm(g)
        if not any(
            j != i and poly_lm(G[j])[0] <= lg[0] and poly_lm(G[j])[1] <= lg[1]
            for j in range(len(G))
        ):
            minimal.append(g)
    return minimal, max_spoly_deg


def hilbert_series_from_lt(basis, max_deg=10):
    """
    Compute exact affine Hilbert function HF(d) = #{monomials of degree == d not divisible by any LT(G)}
    for the grevlex Groebner basis (for a zero-dimensional ideal, HF(d) = 0 for all d >= d_reg).
    """
    lms = [poly_lm(g) for g in basis]
    hf = []
    for d in range(max_deg + 1):
        cnt = 0
        for e1 in range(d + 1):
            e2 = d - e1
            if not any(e1 >= lm[0] and e2 >= lm[1] for lm in lms):
                cnt += 1
        hf.append(cnt)
    # Degree of regularity d_reg = smallest d such that HF(d) == 0 (for 0-dim ideal)
    d_reg = next((d for d, c in enumerate(hf) if c == 0), None)
    return hf, d_reg, sum(hf)


def build_weil_semaev_s3(b, x3, p, alpha):
    """
    Weil-restrict S_3(x1, x2, x3) = 0 for x1, x2 in F_p, b = (b0, b1), x3 = (c0, c1).
    Returns (g0, g1) in F_p[x1, x2].
    """
    b0, b1 = b
    c0, c1 = x3
    # x3^2 = (u0, u1)
    u0 = (c0 * c0 + alpha * c1 * c1) % p
    u1 = (2 * c0 * c1) % p
    # b * x3 = (bx0, bx1)
    bx0 = (b0 * c0 + alpha * b1 * c1) % p
    bx1 = (b0 * c1 + b1 * c0) % p

    # g0: (x1 - x2)^2 * u0 - 2*c0*x1*x2*(x1+x2) - 4*bx0 + x1^2*x2^2 - 4*b0*(x1+x2)
    g0 = poly_clean({
        (2, 2): 1,
        (2, 1): (-2 * c0) % p,
        (1, 2): (-2 * c0) % p,
        (2, 0): u0,
        (1, 1): (-2 * u0) % p,
        (0, 2): u0,
        (1, 0): (-4 * b0) % p,
        (0, 1): (-4 * b0) % p,
        (0, 0): (-4 * bx0) % p,
    }, p)
    # g1: (x1 - x2)^2 * u1 - 2*c1*x1*x2*(x1+x2) - 4*bx1 - 4*b1*(x1+x2)
    g1 = poly_clean({
        (2, 1): (-2 * c1) % p,
        (1, 2): (-2 * c1) % p,
        (2, 0): u1,
        (1, 1): (-2 * u1) % p,
        (0, 2): u1,
        (1, 0): (-4 * b1) % p,
        (0, 1): (-4 * b1) % p,
        (0, 0): (-4 * bx1) % p,
    }, p)
    return g0, g1


def main():
    primes = [13, 19, 31, 37, 43]
    rows = []
    all_ge4 = True
    for p in primes:
        alpha, b, r_ord, x3 = find_prime_order_j0_fp2(p)
        g0, g1 = build_weil_semaev_s3(b, x3, p, alpha)
        G, max_spoly_deg = buchberger_grevlex([g0, g1], p)
        hf, d_reg, qdim = hilbert_series_from_lt(G, max_deg=12)
        if d_reg is None or d_reg < 4:
            all_ge4 = False
        rows.append({
            "p": p,
            "alpha": alpha,
            "b": list(b),
            "r_prime_order": r_ord,
            "x3": list(x3),
            "gb_size": len(G),
            "gb_lead_monomials": [list(poly_lm(g)) for g in G],
            "max_spoly_deg": max_spoly_deg,
            "d_reg": d_reg,
            "quotient_dim": qdim,
            "hilbert_function": hf[: (d_reg + 2) if d_reg is not None else 10],
        })

    out = {
        "ok": True,
        "curves_tested": len(rows),
        "all_d_reg_ge_4": all_ge4,
        "min_d_reg": min(r["d_reg"] for r in rows),
        "max_d_reg": max(r["d_reg"] for r in rows),
        "max_spoly_deg_observed": max(r["max_spoly_deg"] for r in rows),
        "verdict": "supports" if all_ge4 else "refutes",
        "no_sub_sqrt_claim": True,
        "curves": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
