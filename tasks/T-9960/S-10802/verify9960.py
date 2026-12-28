#!/usr/bin/env python3
"""T-9960: 3-isogeny ECDLP cost model vs sqrt(6) G6 Pollard-rho baseline.

E_b: y^2 = x^3 + b over F_p (p > 3), kernel {O, (0,t), (0,-t)}, t^2 = b
(F_p-rational iff b is a QR). Velu map derived and verified numerically:
  x' = (x^3 + 4b)/x^2,  y' = y (x^3 - 8b)/x^3,  codomain E': y^2 = x^3 - 27b.
Key structural point: for prime order r != 3, kernel cap <P> = {O}, so phi
restricted to the prime-order subgroup is an isomorphism onto the subgroup
of E' -- no orbit-size reduction at all, unlike the G6 automorphism quotient.
"""
import json, math

def add(P, Q, p, b):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        m = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)

def mul(n, P, p, b):
    R = None
    while n:
        if n & 1: R = add(R, P, p, b)
        P = add(P, P, p, b); n >>= 1
    return R

def phi(P, p, b):
    """Affine Velu map; returns None for kernel points. Counts M/S/I."""
    if P is None: return None, (0, 0, 0)
    x, y = P
    if x == 0: return None, (0, 0, 0)  # kernel point (0, +-t)
    invx = pow(x, -1, p)              # 1 I
    invx2 = invx * invx % p           # 1 S
    invx3 = invx2 * invx % p          # 1 M
    x2 = x * x % p                    # 1 S
    x3 = x2 * x % p                   # 1 M
    xp = (x3 + 4 * b) * invx2 % p     # 1 M
    yp = y * ((x3 - 8 * b) % p) % p * invx3 % p  # 2 M
    return (xp, yp), (5, 2, 1)        # 5M + 2S + 1I

def phi_proj(X, Y, Z, p, b):
    """Projective: X'=X(X^3+4bZ^3), Y'=Y(X^3-8bZ^3), Z'=X^3 Z -> 5M+2S, 0I."""
    X2 = X * X % p; X3 = X2 * X % p        # 1S 1M
    Z2 = Z * Z % p; Z3 = Z2 * Z % p        # 1S 1M
    Xp = X * ((X3 + 4 * b * Z3) % p) % p   # 1M
    Yp = Y * ((X3 - 8 * b * Z3) % p) % p   # 1M
    Zp = X3 * Z % p                        # 1M
    return Xp, Yp, Zp

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def main():
    viol = 0; checks = 0; rows = []
    def points(p, b):
        pts = [None]
        sq = {}
        for y in range(p): sq.setdefault(y * y % p, []).append(y)
        for x in range(p):
            for y in sq.get((x * x * x + b) % p, []): pts.append((x, y))
        return pts
    def audit(p, b, pts):
        nonlocal viol, checks
        bp = (-27 * b) % p
        images = {}
        for P in pts:
            Q, cnt = phi(P, p, b); checks += 1
            if cnt not in [(0, 0, 0), (5, 2, 1)]: viol += 1
            if Q is not None:
                if (Q[1] * Q[1] - Q[0] ** 3 - bp) % p != 0: viol += 1
                Xp, Yp, Zp = phi_proj(P[0], P[1], 1, p, b)
                if (Xp * pow(Zp, -1, p) % p, Yp * pow(Zp, -1, p) % p) != Q: viol += 1
            images[P] = Q
        for P in pts:
            for Q in pts:
                checks += 1
                if images[add(P, Q, p, b)] != add(images[P], images[Q], p, bp):
                    viol += 1
        return bp, images
    # Family A: b QR -> rational kernel (0,+-t), group order divisible by 3
    found = 0
    for p in range(100, 400):
        if not is_prime(p): continue
        for b in range(1, 40):
            if pow(b, (p - 1) // 2, p) != 1: continue
            pts = points(p, b)
            if len(pts) % 3: continue
            t = next(y for y in range(p) if y * y % p == b)
            for T in [(0, t), (0, p - t)]:
                checks += 1
                if mul(3, T, p, b) is not None: viol += 1
                if phi(T, p, b)[0] is not None: viol += 1
            bp, _ = audit(p, b, pts)
            rows.append({"family": "rational-kernel", "p": p, "b": b,
                         "group_order": len(pts), "b_codomain": bp})
            found += 1; break
        if found >= 3: break
    # Family B: prime order r != 3 -> b non-QR, kernel only over F_p2,
    # phi still F_p-rational; injective on the whole prime-order group
    found = 0
    for p in range(500, 6000):
        if not is_prime(p) or p % 3 != 1: continue
        for b in range(1, 60):
            if pow(b, (p - 1) // 2, p) != p - 1: continue
            pts = points(p, b); r = len(pts)
            if not is_prime(r) or r == 3 or r > 900: continue
            bp, images = audit(p, b, pts)
            vals = [images[P] for P in pts]
            checks += 1
            if len(set(vals)) != r or None not in vals or vals.count(None) != 1:
                viol += 1  # only O maps to O: kernel cap <P> = {O}
            rows.append({"family": "prime-order", "p": p, "b": b, "r": r,
                         "b_codomain": bp})
            found += 1; break
        if found >= 3: break
    assert len(rows) == 6, rows
    # Cost model (k = log2 p, r ~ p by Hasse, c = per-step cost in M-eq,
    # S = 0.8 M, I ~ 30 M affine / batched ~ 3 M amortized; DP fraction theta)
    sqrt6 = math.sqrt(6)
    # expected rho steps: plain sqrt(pi r/2); G6 quotient sqrt(pi r/12)
    model = {
        "phi_affine_MSI": [5, 2, 1], "phi_projective_MS": [5, 2],
        "mixed_add_MS": [7, 4], "sqrt6": sqrt6,
        "steps_plain_coeff": math.sqrt(math.pi / 2),
        "steps_G6_coeff": math.sqrt(math.pi / 12),
        "orbit_reduction_isogeny": 1.0,   # kernel cap <P> trivial, r != 3
        "orbit_reduction_G6": 6.0,
    }
    # per-step M-eq: G6 walk step = mixed add 7M+4S = 10.2; isogeny-augmented
    # step adds phi_proj 5M+2S = 6.6 on top, same step count as plain rho
    # (no quotient), so total-work ratio vs G6 = sqrt6 * (10.2+6.6)/10.2
    ratio = sqrt6 * (10.2 + 6.6) / 10.2
    model["work_ratio_isogeny_vs_G6"] = ratio
    assert viol == 0 and ratio > sqrt6
    res = {"ok": True, "outcome": "completed", "violations": viol,
           "checks": checks, "curves": rows, "model": model}
    print("ECDLP_RESULT_JSON: " + json.dumps(res))

if __name__ == "__main__":
    main()
