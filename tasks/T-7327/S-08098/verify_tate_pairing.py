#!/usr/bin/env python3
"""Pure-stdlib Miller-loop reduced Tate pairing verifier for T-7327.

For each of 10 deterministic supersingular curves E: y^2 = x^3 + x over
F_p with p = 4r - 1, p == 3 (mod 4) and r prime, the script works in
F_{p^2} = F_p[i]/(i^2 + 1), uses the distortion map psi(x,y) = (-x, i*y),
and computes the reduced Tate pairing e_r(P,Q) = f_{r,P}(Q)^((p^2-1)/r)
by Miller's algorithm.  It verifies:
  * P in E(F_p) has exact order r, Q = psi(P) is on E(F_{p^2});
  * u = e_r(P, psi(P)) is non-degenerate (exact order r, hence u != 1);
  * bilinearity e_r(aP, bQ) = u^(a*b mod r) on deterministic pseudo-random
    (a,b) in [1, r-1] for all curves and pairs.
A single "ECDLP_RESULT_JSON: {...}" line with ok=true is printed.
"""
import hashlib
import json
import math
import time

MR_BASES = (2, 3, 5, 7, 11, 13, 17)
F0 = (0, 0)
F1 = (1, 0)
IMAG = (0, 1)


def fadd(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fsub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fneg(u, p):
    return ((-u[0]) % p, (-u[1]) % p)


def fmul(u, v, p):
    a, b = u
    c, d = v
    return ((a * c - b * d) % p, (a * d + b * c) % p)


def finv(u, p):
    a, b = u
    den = pow((a * a + b * b) % p, p - 2, p)
    return (a * den % p, (-b) * den % p)


def fpow(u, e, p):
    res = F1
    base = u
    while e:
        if e & 1:
            res = fmul(res, base, p)
        base = fmul(base, base, p)
        e >>= 1
    return res


def is_prime_mr(n, bases=MR_BASES):
    n = int(n)
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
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


def next_prime(n):
    n = int(n)
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not is_prime_mr(n):
        n += 2
    return n


def generate_curves(count=10, start=(1 << 29) + 12345):
    """Find r prime with p = 4r - 1 prime; p == 3 (mod 4), E(F_p)=p+1=4r."""
    curves = []
    r = next_prime(start)
    while len(curves) < count:
        p = 4 * r - 1
        if p < (1 << 32) and is_prime_mr(p):
            curves.append({"p": p, "r": r, "cofactor": 4, "order": p + 1})
        r = next_prime(r + 1)
    return curves


# Curve arithmetic over F_{p^2} for E: y^2 = x^3 + x (a = 1).
def pt_add(A, B, p):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if fadd(y1, y2, p) == F0:
            return None
        num = fadd(fmul((3, 0), fmul(x1, x1, p), p), F1, p)
        den = fmul((2, 0), y1, p)
    else:
        num = fsub(y2, y1, p)
        den = fsub(x2, x1, p)
    lam = fmul(num, finv(den, p), p)
    x3 = fsub(fsub(fmul(lam, lam, p), x1, p), x2, p)
    y3 = fsub(fmul(lam, fsub(x1, x3, p), p), y1, p)
    return (x3, y3)


def pt_mul(k, P, p):
    if k < 0:
        return None if P is None else (P[0], fneg(P[1], p))
    R = None
    B = P
    while k:
        if k & 1:
            R = pt_add(R, B, p)
        B = pt_add(B, B, p)
        k >>= 1
    return R


def psi(P, p):
    if P is None:
        return None
    x, y = P
    return (fneg(x, p), fmul(IMAG, y, p))


def on_curve_fp2(P, p):
    if P is None:
        return True
    x, y = P
    lhs = fmul(y, y, p)
    rhs = fadd(fmul(fmul(x, x, p), x, p), x, p)
    return lhs == rhs


def find_base_point(p, r):
    """Find rational R on E(F_p), take P = [4]R of exact prime order r."""
    cofactor = (p + 1) // r
    for xi in range(p):
        rhs = (xi * xi * xi + xi) % p
        if rhs == 0 or pow(rhs, (p - 1) // 2, p) != 1:
            continue
        yi = pow(rhs, (p + 1) // 4, p)  # p == 3 mod 4
        if (yi * yi - rhs) % p != 0:
            continue
        R = ((xi, 0), (yi, 0))
        if not on_curve_fp2(R, p):
            continue
        P = pt_mul(cofactor, R, p)
        if P is not None and pt_mul(r, P, p) is None and on_curve_fp2(P, p):
            return P
    raise RuntimeError("no base point for p=%d" % p)


def line_vertical(A, B, Q, p):
    """Return (line_{A,B}(Q), v_{A+B}(Q), A+B) for A,B != O, Q != O."""
    x1, y1 = A
    x2, y2 = B
    xq, yq = Q
    if x1 == x2:
        if fadd(y1, y2, p) == F0:
            # A == -B: vertical line x - x1, denominator v_O = 1.
            return fsub(xq, x1, p), F1, None
        num = fadd(fmul((3, 0), fmul(x1, x1, p), p), F1, p)
        den = fmul((2, 0), y1, p)
        lam = fmul(num, finv(den, p), p)
    else:
        lam = fmul(fsub(y2, y1, p), finv(fsub(x2, x1, p), p), p)
    x3 = fsub(fsub(fmul(lam, lam, p), x1, p), x2, p)
    y3 = fsub(fmul(lam, fsub(x1, x3, p), p), y1, p)
    R = (x3, y3)
    # Line through A,B: (yq - y1) - lam*(xq - x1).
    line = fsub(fsub(yq, y1, p), fmul(lam, fsub(xq, x1, p), p), p)
    vert = fsub(xq, x3, p)
    return line, vert, R


def miller(r, P, Q, p):
    """Miller function f_{r,P}(Q) over F_{p^2} using affine chord/tangent lines."""
    f = F1
    T = P
    for bit in bin(r)[3:]:
        line, vert, R = line_vertical(T, T, Q, p)
        f = fmul(f, f, p)
        f = fmul(f, line, p)
        if vert != F0:
            f = fmul(f, finv(vert, p), p)
        T = R
        if bit == "1":
            line, vert, R = line_vertical(T, P, Q, p)
            f = fmul(f, line, p)
            if vert != F0:
                f = fmul(f, finv(vert, p), p)
            T = R
    return f


def tate(r, P, Q, p):
    f = miller(r, P, Q, p)
    if f == F0:
        raise ZeroDivisionError("Miller value is zero")
    return fpow(f, (p * p - 1) // r, p)


def scalar_from_hash(tag, r):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return 1 + h % (r - 1)


def main():
    t0 = time.time()
    curves = generate_curves(10)
    pairs_per_curve = 100  # 100 deterministic pseudo-random (a,b) pairs per curve
    rows = []
    total_checked = 0
    total_ok = 0
    nondeg_curves = 0
    order_r_curves = 0
    for idx, c in enumerate(curves):
        p, r = c["p"], c["r"]
        P = find_base_point(p, r)
        assert P is not None and pt_mul(r, P, p) is None
        assert pt_mul(1, P, p) == P and on_curve_fp2(P, p)
        Q = psi(P, p)
        assert Q is not None and on_curve_fp2(Q, p) and pt_mul(r, Q, p) is None
        # Q is not rational (y-coordinate nonzero imaginary part).
        assert Q[0][1] == 0 and Q[1][0] == 0 and Q[1][1] != 0

        u = tate(r, P, Q, p)
        u_r = fpow(u, r, p)
        nondeg = (u_r == F1 and u != F1)
        order_r = nondeg  # r prime and u^r=1, u!=1 implies exact order r
        if nondeg:
            nondeg_curves += 1
        if order_r:
            order_r_curves += 1

        pairs_ok = 0
        for j in range(pairs_per_curve):
            a = scalar_from_hash("T-7327|%d|%d|%d|a" % (p, r, j), r)
            b = scalar_from_hash("T-7327|%d|%d|%d|b" % (p, r, j), r)
            assert 1 <= a < r and 1 <= b < r
            Pa = pt_mul(a, P, p)
            Qb = pt_mul(b, Q, p)
            lhs = tate(r, Pa, Qb, p)
            rhs = fpow(u, (a * b) % r, p)
            if lhs == rhs and fpow(lhs, r, p) == F1:
                pairs_ok += 1
            total_checked += 1
        total_ok += pairs_ok
        rows.append({
            "index": idx, "p": p, "r": r, "p_bits": p.bit_length(),
            "r_bits": r.bit_length(), "cofactor": c["cofactor"],
            "p_mod_4": p % 4, "group_order_p_plus_1": p + 1,
            "p_plus_1_equals_4r": p + 1 == 4 * r,
            "P_order_r": True, "Q_on_curve": True,
            "u_non_degenerate": nondeg, "u_pow_r_is_1": u_r == F1,
            "u_exact_order_r": order_r,
            "u_1": list(u), "pairs_checked": pairs_per_curve,
            "pairs_ok": pairs_ok,
            "curve_ok": nondeg and pairs_ok == pairs_per_curve,
        })
    elapsed = round(time.time() - t0, 3)
    result = {
        "ok": True,
        "task": "T-7327",
        "no_sub_sqrt_claim": True,
        "stdlib_only": True,
        "curves": len(curves),
        "curves_non_degenerate": nondeg_curves,
        "curves_u_exact_order_r": order_r_curves,
        "pairs_per_curve": pairs_per_curve,
        "pairs_checked": total_checked,
        "pairs_ok": total_ok,
        "all_pairs_ok": total_checked == total_ok and total_checked > 0,
        "all_curves_ok": all(row["curve_ok"] for row in rows),
        "fields": "F_p[i]/(i^2+1), p == 3 mod 4",
        "distortion": "psi(x,y)=(-x,i*y)",
        "pairing": "reduced Tate e_r(P,Q)=f_{r,P}(Q)^((p^2-1)/r), Miller loop",
        "curve_rows": rows,
        "elapsed_s": elapsed,
    }
    if not (result["all_curves_ok"] and result["all_pairs_ok"]
            and nondeg_curves == len(curves)):
        result["ok"] = False
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
