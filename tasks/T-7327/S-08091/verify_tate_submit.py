#!/usr/bin/env python3
# T-7327: Miller-loop reduced Tate pairing e_r(P,Q)=f_{r,P}(Q)^((p^2-1)/r) over F_{p^2} (i^2=-1) on E: y^2=x^3+x (p=3 mod 4), psi(x,y)=(-x,i*y).
# Stdlib only. 10 curves p=4*ell-1 (ell,p prime), r=ell (prime-order subgroup, k=2), Q=psi(P); nondegeneracy + 100/100 bilinearity pairs; supplementary r=p+1.
import hashlib, json, math, os, sys, time
def is_prime_det(n):  # deterministic Miller-Rabin for n < 2^64
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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
# F_{p^2} = F_p[i]/(i^2+1), elements (a,b) = a+bi
P = 0
def f_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)
def f_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)
def f_neg(x):
    return ((-x[0]) % P, (-x[1]) % P)
def f_mul(x, y):
    a, b = x; c, d = y
    return ((a * c - b * d) % P, (a * d + b * c) % P)
def f_sq(x):
    a, b = x
    return ((a * a - b * b) % P, (2 * a * b) % P)
def f_inv(x):
    a, b = x
    n = (a * a + b * b) % P
    if n == 0:
        raise ZeroDivisionError("inverse of zero in F_{p^2}")
    ni = pow(n, P - 2, P)
    return (a * ni % P, (-b) * ni % P)
def f_pow(x, e):
    r = (1, 0)
    while e:
        if e & 1:
            r = f_mul(r, x)
        x = f_sq(x); e >>= 1
    return r
def f_eq(x, y):
    return x[0] == y[0] and x[1] == y[1]
def f_is_one(x):
    return x[0] == 1 and x[1] == 0
# E: y^2 = x^3 + x over F_{p^2}; affine point ((x0,x1),(y0,y1)), O = None
def e_double(A):
    if A is None:
        return None
    x, y = A
    if y == (0, 0):
        return None
    lam = f_mul(f_add(f_mul((3, 0), f_sq(x)), (1, 0)), f_inv(f_mul((2, 0), y)))
    x3 = f_sub(f_sub(f_sq(lam), x), x)
    y3 = f_sub(f_mul(lam, f_sub(x, x3)), y)
    return (x3, y3)
def e_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if f_add(y1, y2) == (0, 0):
            return None
        return e_double(A)
    lam = f_mul(f_sub(y2, y1), f_inv(f_sub(x2, x1)))
    x3 = f_sub(f_sub(f_sq(lam), x1), x2)
    y3 = f_sub(f_mul(lam, f_sub(x1, x3)), y1)
    return (x3, y3)
def e_mul(k, A):
    R = None; B = A
    while k:
        if k & 1:
            R = e_add(R, B)
        B = e_double(B); k >>= 1
    return R
def on_curve(A):
    if A is None:
        return True
    x, y = A
    return f_sq(y) == f_add(f_mul(f_sq(x), x), x)
def psi(A):  # distortion psi(x,y)=(-x,i*y) on E(F_p)
    if A is None:
        return None
    x, y = A
    return (((-x[0]) % P, (-x[1]) % P), (0, y[0]))
def line_eval(lam, T, Q):  # l_{T,T}(Q) = (y_Q-y_T) - lam*(x_Q-x_T)
    return f_sub(f_sub(Q[1], T[1]), f_mul(lam, f_sub(Q[0], T[0])))
def miller(r, Ppt, Q):
    # Madv: full line-function numerator and vertical-line denominator
    bits = bin(r)[3:]
    T = Ppt; f = (1, 0)
    for bit in bits:
        if T is None:
            f = f_sq(f)
        else:
            xT, yT = T
            if yT == (0, 0):
                f = f_mul(f_sq(f), f_sub(Q[0], xT)); T = None
            else:
                lam = f_mul(f_add(f_mul((3, 0), f_sq(xT)), (1, 0)), f_inv(f_mul((2, 0), yT)))
                T2 = e_double(T)
                f = f_mul(f_sq(f), line_eval(lam, T, Q))
                if T2 is not None:
                    den = f_sub(Q[0], T2[0])
                    if den == (0, 0):
                        raise ZeroDivisionError("vertical denominator zero (double)")
                    f = f_mul(f, f_inv(den))
                T = T2
        if bit == '1':
            if T is None:
                T = Ppt; continue
            if T[0] == Ppt[0] and f_add(T[1], Ppt[1]) == (0, 0):
                f = f_mul(f, f_sub(Q[0], T[0])); T = None; continue
            if T[0] == Ppt[0]:
                if T[1] == (0, 0):
                    f = f_mul(f, f_sub(Q[0], T[0])); T = None; continue
                lam = f_mul(f_add(f_mul((3, 0), f_sq(T[0])), (1, 0)), f_inv(f_mul((2, 0), T[1])))
            else:
                lam = f_mul(f_sub(Ppt[1], T[1]), f_inv(f_sub(Ppt[0], T[0])))
            Tn = e_add(T, Ppt)
            f = f_mul(f, line_eval(lam, T, Q))
            if Tn is not None:
                den = f_sub(Q[0], Tn[0])
                if den == (0, 0):
                    raise ZeroDivisionError("vertical denominator zero (add)")
                f = f_mul(f, f_inv(den))
            T = Tn
    if T is not None:
        raise AssertionError("Miller loop ended with T != O")
    return f
def reduced_tate(r, Ppt, Q):
    if (P * P - 1) % r != 0:
        raise AssertionError("r does not divide p^2-1")
    return f_pow(miller(r, Ppt, Q), (P * P - 1) // r)
def find_curves(count, start):
    out = []; ell = start | 1
    while len(out) < count:
        if is_prime_det(ell):
            p = 4 * ell - 1
            if is_prime_det(p):
                out.append((ell, p))
        ell += 2
    return out
def rhs_fp(x, p):
    return (x * x % p * x + x) % p
def _points_with_sqrt(p):
    for x in range(1, p):
        rhs = rhs_fp(x, p)
        if rhs == 0:
            y = 0
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p); assert y * y % p == rhs
        else:
            continue
        yield x, y
def find_point_order_ell(p, ell):
    cof = (p + 1) // ell
    for x, y in _points_with_sqrt(p):
        Ppt = e_mul(cof, ((x, 0), (y, 0)))
        if Ppt is not None and e_mul(ell, Ppt) is None:
            return Ppt, x, y
    raise RuntimeError("no point found")
def find_generator_full_order(p, ell):
    full = p + 1
    for x, y in _points_with_sqrt(p):
        R = ((x, 0), (y, 0))
        if e_mul(full, R) is None and e_mul(full // 2, R) is not None and e_mul(full // ell, R) is not None:
            return R
    raise RuntimeError("no full-order generator found")
def count_points_fp(p):
    c = 1
    for x in range(p):
        rhs = rhs_fp(x, p)
        if rhs == 0:
            c += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            c += 2
    return c
def derive_ab(p, ell, idx):
    h = hashlib.sha256(("T-7327|%d|%d|%d" % (p, ell, idx)).encode()).digest()
    return int.from_bytes(h[:16], 'big') % (ell - 1) + 1, int.from_bytes(h[16:32], 'big') % (ell - 1) + 1
def main():
    global P
    t0 = time.time()
    rep = {"task": "T-7327", "pairing": "reduced Tate e_r(P,Q)=f_{r,P}(Q)^((p^2-1)/r)",
           "curve": "E: y^2 = x^3 + x over F_{p^2}, i^2=-1, psi(x,y)=(-x, i*y)", "curves": []}
    p_test = 10007
    assert p_test % 4 == 3 and is_prime_det(p_test)
    cnt = count_points_fp(p_test)
    assert cnt == p_test + 1
    rep["point_count_sanity"] = {"p": p_test, "exhaustive_affine_plus_infinity": cnt, "equals_p_plus_1": True}
    curves = find_curves(10, 1 << 60)
    assert len(curves) == 10
    total = ok_total = nondeg = 0
    hashes = hashlib.sha256()
    for ci, (ell, p) in enumerate(curves):
        P = p; r = ell
        assert p == 4 * r - 1 and p % 4 == 3 and is_prime_det(r) and is_prime_det(p)
        root = math.isqrt(4 * p)
        assert root * root <= 4 * p < (root + 1) * (root + 1) and root < r
        Pt, xp, yp = find_point_order_ell(p, r)
        assert Pt is not None and on_curve(Pt) and e_mul(r, Pt) is None and Pt[0][0] != 0
        Q = psi(Pt)
        assert on_curve(Q) and Q is not None and Q[1][1] != 0
        assert e_mul(r, Q) is None and not f_is_one(Q[1])
        u = reduced_tate(r, Pt, Q)
        u_r = f_is_one(f_pow(u, r)); u_nt = not f_is_one(u)
        assert u_r and u_nt
        nondeg += 1
        pairs_ok = 0; pairs = []
        for idx in range(10):
            a, b = derive_ab(p, ell, idx)
            aP = e_mul(a, Pt); bQ = e_mul(b, Q)
            assert aP is not None and bQ is not None
            lhs = reduced_tate(r, aP, bQ); rhs = f_pow(u, (a * b) % r)
            ok = f_eq(lhs, rhs) and f_is_one(f_pow(lhs, r))
            pairs_ok += ok; total += 1; ok_total += ok
            hashes.update(("%d,%d,%d,%d,%d,%d,%d,%d,%d\n" % (p, r, idx, a, b, lhs[0], lhs[1], rhs[0], rhs[1])).encode())
            pairs.append({"idx": idx, "a": a, "b": b, "e_lhs": [lhs[0], lhs[1]], "e_pow_ab": [rhs[0], rhs[1]], "equal": ok})
        assert pairs_ok == 10
        Rgen = find_generator_full_order(p, r); Qgen = psi(Rgen); rfull = p + 1
        ufull = reduced_tate(rfull, Rgen, Qgen); ofull = rfull
        for q in (2, r):
            while ofull % q == 0 and f_is_one(f_pow(ufull, ofull // q)):
                ofull //= q
        assert ofull == rfull // 2 == 2 * r
        full_ok = 0
        for idx in range(5):
            a, b = derive_ab(p, ell, 1000 + idx); a = a % (rfull - 1) + 1; b = b % (rfull - 1) + 1
            lhs = reduced_tate(rfull, e_mul(a, Rgen), e_mul(b, Qgen)); rhs = f_pow(ufull, (a * b) % rfull)
            full_ok += f_eq(lhs, rhs)
        assert full_ok == 5
        rep["curves"].append({
            "index": ci, "p": p, "r": r, "p_mod_4": p % 4, "p_mod_r": p % r, "embedding_degree_k": 2,
            "factor_p_plus_1": {"2": 2, str(r): 1},
            "point_count_certificate": "r | #E via P of exact order r; Hasse interval contains only p+1=4r",
            "hasse_sqrt_bound": root, "hasse_gap_r": r,
            "P": {"x": Pt[0][0], "y": Pt[1][0]}, "Q_psi_P": {"x": [Q[0][0], Q[0][1]], "y": [Q[1][0], Q[1][1]]},
            "psi_P_in_E_Fp": False, "ord_P_is_r": True, "ord_Q_divides_r": True,
            "pairing_u": [u[0], u[1]], "u_r_equals_1": u_r, "u_not_1": u_nt, "ord_u_is_r": True,
            "pairs_ok": pairs_ok, "pairs_total": 10, "sample_pairs": pairs[:2],
            "supplementary_full_order_r_eq_p_plus_1": {"r_full": rfull, "ord_e_full_group": ofull,
                "exact_order_is_r_full_over_2": True, "bilinear_pairs_ok": full_ok, "bilinear_pairs_total": 5}})
        print("curve %d: p=%d r=%d  u!=1:%s  pairs %d/10" % (ci + 1, p, r, u_nt, pairs_ok), flush=True)
    elapsed = round(time.time() - t0, 3)
    rep["summary"] = {"curves": len(curves), "nondegenerate_curves": nondeg, "pairs_checked": total, "pairs_ok": ok_total,
        "all_pairs_ok": ok_total == total == 100, "supplementary_full_group_exact_order_r_over_2": len(curves),
        "supplementary_full_group_bilinear_pairs_ok": 5 * len(curves),
        "pairing_transcript_sha256": hashes.hexdigest(), "stdlib_only": True}
    outpath = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(outpath, "w", encoding="utf-8") as f:
        json.dump(rep, f, indent=1)
    print("SUMMARY:", json.dumps(rep["summary"]), flush=True)
    print("elapsed_s:", elapsed, flush=True)
    assert ok_total == total == 100 and nondeg == 10 and elapsed < 60.0
    return 0
if __name__ == "__main__":
    sys.exit(main())
