#!/usr/bin/env python3
"""T-10989: Exact LLL pseudorandomness of dyadic-doubling q-ary x-coordinate kernel lattices.

Pure standard library. Exact rational delta=3/4 LLL via Fraction Gram-Schmidt.
"""
import json
import math
import hashlib
from fractions import Fraction


CURVES = [
    # (p, a, b, r, Px, Py)
    (4003, 1, 18, 4093, 2, 310),
    (5003, 2, 13, 5011, 1, 4),
    (6007, 3, 2, 5939, 2, 4),
    (7019, 4, 3, 6971, 2, 1306),
    (8011, 5, 20, 8069, 7, 1435),
    (9007, 6, 13, 8887, 2, 1917),
]

M = 120
DELTA = Fraction(3, 4)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def point_count(p, a, b):
    total = p + 1
    for x in range(p):
        total += legendre((x * x * x + a * x + b) % p, p)
    return total


def sqrt_mod_prime(n, p):
    n %= p
    if n == 0:
        return [0]
    if pow(n, (p - 1) // 2, p) != 1:
        return []
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return [r, (-r) % p]
    # Tonelli-Shanks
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
        i = 0
        t2 = t
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return [r, (-r) % p]


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def gram_schmidt(B):
    n = len(B)
    Bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    norm = [Fraction(0) for _ in range(n)]
    for i in range(n):
        vi = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][t]) * Bstar[j][t] for t in range(n))
            mu[i][j] = num / norm[j]
            for t in range(n):
                vi[t] -= mu[i][j] * Bstar[j][t]
        Bstar.append(vi)
        norm[i] = sum(vi[t] * vi[t] for t in range(n))
        if norm[i] == 0:
            raise RuntimeError("dependent basis")
    return Bstar, mu, norm


def nearest_int(fr):
    # floor(fr + 1/2), guarantees |fr - q| <= 1/2
    return math.floor(fr + Fraction(1, 2))


def lll_exact(B, delta=DELTA):
    n = len(B)
    B = [list(map(int, row)) for row in B]
    _, mu, norm = gram_schmidt(B)
    k = 1
    steps = 0
    half = Fraction(1, 2)
    while k < n:
        steps += 1
        if steps > 100000:
            raise RuntimeError("LLL step limit exceeded")
        # Size-reduce b_k against b_{k-1}, ..., b_0.
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = nearest_int(mu[k][j])
                B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                for l in range(j):
                    mu[k][l] -= q * mu[j][l]
                mu[k][j] -= q
        # Lovasz condition.
        if norm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            _, mu, norm = gram_schmidt(B)
            k = max(k - 1, 1)
    return B


def lll_float(B, delta=0.75):
    """Fast floating-point LLL; output is always verified exactly afterwards."""
    n = len(B)
    B = [list(map(int, row)) for row in B]
    Bstar = []
    mu = [[0.0] * n for _ in range(n)]
    norm = [0.0] * n
    for i in range(n):
        vi = [float(x) for x in B[i]]
        for j in range(i):
            num = sum(float(B[i][t]) * Bstar[j][t] for t in range(n))
            mu[i][j] = num / norm[j]
            m = mu[i][j]
            for t in range(n):
                vi[t] -= m * Bstar[j][t]
        Bstar.append(vi)
        norm[i] = sum(v * v for v in vi)
        if norm[i] <= 0.0:
            raise RuntimeError("dependent basis (float)")
    k = 1
    steps = 0
    while k < n:
        steps += 1
        if steps > 100000:
            raise RuntimeError("LLL step limit exceeded (float)")
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = math.floor(mu[k][j] + 0.5)
                if q != 0:
                    B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                    for l in range(j):
                        mu[k][l] -= q * mu[j][l]
                    mu[k][j] -= q
        if norm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            # Recompute GS
            Bstar = []
            mu = [[0.0] * n for _ in range(n)]
            norm = [0.0] * n
            for i in range(n):
                vi = [float(x) for x in B[i]]
                for j in range(i):
                    num = sum(float(B[i][t]) * Bstar[j][t] for t in range(n))
                    mu[i][j] = num / norm[j]
                    m = mu[i][j]
                    for t in range(n):
                        vi[t] -= m * Bstar[j][t]
                Bstar.append(vi)
                norm[i] = sum(v * v for v in vi)
                if norm[i] <= 0.0:
                    raise RuntimeError("dependent basis (float) after swap")
            k = max(k - 1, 1)
    return B


def det_int(B):
    n = len(B)
    Mx = [[Fraction(x) for x in row] for row in B]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if Mx[r][i] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            Mx[i], Mx[piv] = Mx[piv], Mx[i]
            det = -det
        det *= Mx[i][i]
        inv = Mx[i][i]
        for r in range(i + 1, n):
            f = Mx[r][i] / inv
            if f != 0:
                for c in range(i, n):
                    Mx[r][c] -= f * Mx[i][c]
    assert det.denominator == 1
    return int(det)


def build_qary_basis(v, p):
    """Build 4x4 q-ary kernel lattice basis from vector v in F_p^4.
    Row 0: (p, 0, 0, 0)
    Row j (j=1,2,3): (-v_j * v_0^{-1} mod p, e_j) where e_j is j-th standard basis in Z^3
    """
    v0_inv = pow(v[0], -1, p)
    B = []
    # Row 0
    B.append([p, 0, 0, 0])
    # Rows 1, 2, 3
    for j in range(1, 4):
        row = [0] * 4
        row[0] = (-v[j] * v0_inv) % p
        row[j] = 1
        B.append(row)
    return B


def check_reduced_qary(Bred, vec, p):
    """Return list of violation descriptions and (b1sq, log_ortho_defect)."""
    v = []
    d = det_int(Bred)
    if abs(d) != p:
        v.append("det")
    # kernel congruence: for each row b, sum(b_i * vec_i) ≡ 0 (mod p)
    for row in Bred:
        s = sum(row[i] * vec[i] for i in range(4)) % p
        if s != 0:
            v.append("kernel")
            break
    _, mu, norm = gram_schmidt(Bred)
    for i in range(4):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                v.append("size")
    for i in range(1, 4):
        if norm[i] < (DELTA - mu[i][i - 1] * mu[i][i - 1]) * norm[i - 1]:
            v.append("lovasz")
    # compute metrics
    b1sq = sum(x * x for x in Bred[0])
    prod_norm = 1.0
    for i in range(4):
        prod_norm *= math.sqrt(float(norm[i]))
    eta = math.log(prod_norm / p)
    gamma = math.sqrt(b1sq) / (p ** 0.25)
    return v, gamma, eta


def welch_z(xs, ys):
    nx, ny = len(xs), len(ys)
    mx = sum(xs) / nx
    my = sum(ys) / ny
    vx = sum((x - mx) ** 2 for x in xs) / (nx - 1)
    vy = sum((y - my) ** 2 for y in ys) / (ny - 1)
    se = math.sqrt(vx / nx + vy / ny)
    if se == 0:
        return 0.0
    return (mx - my) / se


def sha256_mod(s, mod):
    h = hashlib.sha256(s.encode()).digest()
    val = int.from_bytes(h, "big")
    return val % mod


def main():
    results = {}
    total_violations = 0
    fallbacks = 0
    all_curves_ok = True
    zs_gamma = {}
    zs_eta = {}
    
    for idx, (p, a, b, r, Px, Py) in enumerate(CURVES):
        i = idx + 1  # curve index 1..6
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        cnt = point_count(p, a, b)
        cnt_ok = (cnt == r)
        P = (Px, Py)
        p_on = on_curve(P, a, b, p)
        p_order = ec_mul(r, P, a, p) is None
        curve_ok = p_prime and r_prime and cnt_ok and p_on and p_order
        if not curve_ok:
            all_curves_ok = False
            print(f"Curve {i} certification failed: p_prime={p_prime}, r_prime={r_prime}, cnt={cnt}, r={r}, cnt_ok={cnt_ok}, p_on={p_on}, p_order={p_order}")

        curve_gammas = []
        curve_etas = []
        control_gammas = []
        control_etas = []
        violations = []
        n_fail = 0
        
        # Dyadic-doubling lattices
        for m in range(M):
            # k_m = 1 + (SHA256("D06-dyadic:i:m") mod (r - 1))
            # advance counter if x([k]P) == 0 mod p
            base_seed = f"D06-dyadic:{i}:{m}"
            counter = 0
            while True:
                k = 1 + sha256_mod(f"{base_seed}:{counter}", r - 1)
                counter += 1
                R = ec_mul(k, P, a, p)
                if R is None:
                    n_fail += 1
                    continue
                x0 = R[0]
                if x0 == 0:
                    continue  # advance counter
                break
            
            # Compute dyadic doubling x-coordinates
            v = []
            for d in [1, 2, 4, 8]:
                R = ec_mul(k * d, P, a, p)
                if R is None:
                    n_fail += 1
                    v.append(0)
                else:
                    v.append(R[0])
            
            B = build_qary_basis(v, p)
            Bred = lll_float(B)
            viols, gamma, eta = check_reduced_qary(Bred, v, p)
            if viols:
                fallbacks += 1
                Bred = lll_exact(B, DELTA)
                viols, gamma, eta = check_reduced_qary(Bred, v, p)
            if viols:
                violations.append((p, "dyadic", m, viols))
                total_violations += 1
            curve_gammas.append(gamma)
            curve_etas.append(eta)
        
        # Control lattices
        for m in range(M):
            # w in F_p^× × F_p^3 seeded via SHA256("D06-ctrl:i:m:j")
            w = []
            for j in range(4):
                val = sha256_mod(f"D06-ctrl:{i}:{m}:{j}", p)
                if j == 0 and val == 0:
                    val = 1  # F_p^× for first coordinate
                w.append(val)
            
            B = build_qary_basis(w, p)
            Bred = lll_float(B)
            viols, gamma, eta = check_reduced_qary(Bred, w, p)
            if viols:
                fallbacks += 1
                Bred = lll_exact(B, DELTA)
                viols, gamma, eta = check_reduced_qary(Bred, w, p)
            if viols:
                violations.append((p, "control", m, viols))
                total_violations += 1
            control_gammas.append(gamma)
            control_etas.append(eta)
        
        z_gamma = welch_z(curve_gammas, control_gammas)
        z_eta = welch_z(curve_etas, control_etas)
        zs_gamma[str(p)] = z_gamma
        zs_eta[str(p)] = z_eta
        
        results[str(p)] = {
            "p": p, "a": a, "b": b, "r": r,
            "P": [Px, Py],
            "p_prime": p_prime, "r_prime": r_prime,
            "point_count": cnt, "count_matches": cnt_ok,
            "P_on_curve": p_on, "P_order_r": p_order,
            "orbit_failures": n_fail,
            "curve_mean_gamma": sum(curve_gammas) / len(curve_gammas),
            "control_mean_gamma": sum(control_gammas) / len(control_gammas),
            "curve_std_gamma": math.sqrt(sum((x - sum(curve_gammas)/len(curve_gammas))**2 for x in curve_gammas) / (len(curve_gammas)-1)),
            "control_std_gamma": math.sqrt(sum((x - sum(control_gammas)/len(control_gammas))**2 for x in control_gammas) / (len(control_gammas)-1)),
            "curve_mean_eta": sum(curve_etas) / len(curve_etas),
            "control_mean_eta": sum(control_etas) / len(control_etas),
            "curve_std_eta": math.sqrt(sum((x - sum(curve_etas)/len(curve_etas))**2 for x in curve_etas) / (len(curve_etas)-1)),
            "control_std_eta": math.sqrt(sum((x - sum(control_etas)/len(control_etas))**2 for x in control_etas) / (len(control_etas)-1)),
            "welch_z_gamma": z_gamma,
            "welch_z_eta": z_eta,
            "violations": len(violations),
            "n_dyadic": len(curve_gammas),
            "n_control": len(control_gammas),
        }

    Z_pool_gamma = sum(zs_gamma.values()) / math.sqrt(len(CURVES))
    Z_pool_eta = sum(zs_eta.values()) / math.sqrt(len(CURVES))
    max_abs_z_gamma = max(abs(z) for z in zs_gamma.values())
    max_abs_z_eta = max(abs(z) for z in zs_eta.values())
    max_abs_z = max(max_abs_z_gamma, max_abs_z_eta)
    Z_pool = max(abs(Z_pool_gamma), abs(Z_pool_eta))
    
    supported = (all_curves_ok and 
                 total_violations == 0 and 
                 max_abs_z_gamma <= 3.0 and 
                 max_abs_z_eta <= 3.0 and 
                 abs(Z_pool_gamma) <= 2.5 and 
                 abs(Z_pool_eta) <= 2.5)
    verdict = "supports" if supported else "refutes"
    
    out = {
        "ok": True,
        "outcome": verdict,
        "curves_certified": all_curves_ok,
        "total_violations": total_violations,
        "exact_fallback_count": fallbacks,
        "max_abs_z_gamma": max_abs_z_gamma,
        "max_abs_z_eta": max_abs_z_eta,
        "Z_pool_gamma": Z_pool_gamma,
        "Z_pool_eta": Z_pool_eta,
        "z_by_p_gamma": zs_gamma,
        "z_by_p_eta": zs_eta,
        "supported": supported,
        "per_curve": results,
    }
    print(json.dumps(out, sort_keys=True))
    
    # human-readable summary to stderr
    import sys
    print("SUMMARY", json.dumps({
        "outcome": verdict, 
        "curves_certified": all_curves_ok,
        "total_violations": total_violations,
        "max_abs_z_gamma": max_abs_z_gamma,
        "max_abs_z_eta": max_abs_z_eta,
        "Z_pool_gamma": Z_pool_gamma,
        "Z_pool_eta": Z_pool_eta
    }), file=sys.stderr)
    for p in sorted(zs_gamma, key=int):
        print(f"p={p} z_gamma={zs_gamma[p]:.6f} z_eta={zs_eta[p]:.6f} "
              f"curve_gamma={results[p]['curve_mean_gamma']:.6f} control_gamma={results[p]['control_mean_gamma']:.6f} "
              f"curve_eta={results[p]['curve_mean_eta']:.6f} control_eta={results[p]['control_mean_eta']:.6f}", file=sys.stderr)


if __name__ == "__main__":
    main()