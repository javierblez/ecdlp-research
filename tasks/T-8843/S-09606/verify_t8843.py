#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8843:
Optimal Ate vs Tate pairing Miller-loop bit-length ratio on BN curves and
full F_{p^12} Tate pairing + MOV transfer on the smallest prime-pair curve.

Part 1: enumerate BN seeds u with 36u^4+36u^3+24u^2+6u+1 and
36u^4+36u^3+18u^2+6u+1 both prime for |u| <= 200 plus BN254, and compare
ceil(log2 r(u)) vs ceil(log2 |6u+2|).  Note: the universal >= 3.5 bound
over all |u| >= 50 is tested and reported with any counterexamples.

Part 2: on the smallest prime-pair BN seed u=-1 (p=19, r=13, E: y^2=x^3+2)
build the full tower F_{p^2} subset F_{p^6} subset F_{p^12} using
xi=1+3i (non-square, non-cube in F_{p^2}), the sextic twist E': y^2=x^3+2*xi
(with order 325=13*25), and a Tate Miller loop over the full order r.
Verify non-degeneracy, 25/25 bilinearity checks e(aP,bQ)=e(P,Q)^{ab},
and 10/10 MOV DLP transfers into mu_r subset F_{p^12}^*.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

# ---------- BN seed enumeration ----------
def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022) if n < (1 << 64) else small
    for a in bases:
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


def bn_p(u):
    return 36 * u ** 4 + 36 * u ** 3 + 24 * u ** 2 + 6 * u + 1


def bn_r(u):
    return 36 * u ** 4 + 36 * u ** 3 + 18 * u ** 2 + 6 * u + 1


def ceil_log2(n):
    return (n - 1).bit_length()


# ---------- F_{p^2} tower for small BN curve ----------
P = 19
R = 13
B = 2
XI = (1, 3)
SEED = 8843
BIL_TRIALS = 25
MOV_TRIALS = 10

F2Z = (0, 0)
F2O = (1, 0)


def f2_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def f2_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def f2_neg(a):
    return ((-a[0]) % P, (-a[1]) % P)


def f2_mul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) % P,
            (a[0] * b[1] + a[1] * b[0]) % P)


def f2_sq(a):
    return ((a[0] * a[0] - a[1] * a[1]) % P, (2 * a[0] * a[1]) % P)


def f2_inv(a):
    d = pow((a[0] * a[0] + a[1] * a[1]) % P, -1, P)
    return (a[0] * d % P, (-a[1]) * d % P)


def f2_pow(a, e):
    r = F2O
    while e:
        if e & 1:
            r = f2_mul(r, a)
        a = f2_sq(a)
        e >>= 1
    return r


F6Z = (F2Z, F2Z, F2Z)
F6O = (F2O, F2Z, F2Z)


def f6_add(a, b):
    return (f2_add(a[0], b[0]), f2_add(a[1], b[1]), f2_add(a[2], b[2]))


def f6_sub(a, b):
    return (f2_sub(a[0], b[0]), f2_sub(a[1], b[1]), f2_sub(a[2], b[2]))


def f6_neg(a):
    return (f2_neg(a[0]), f2_neg(a[1]), f2_neg(a[2]))


def f6_mul(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    c0 = f2_add(f2_mul(a0, b0),
                f2_mul(XI, f2_add(f2_mul(a1, b2), f2_mul(a2, b1))))
    c1 = f2_add(f2_add(f2_mul(a0, b1), f2_mul(a1, b0)),
                f2_mul(XI, f2_mul(a2, b2)))
    c2 = f2_add(f2_add(f2_mul(a0, b2), f2_mul(a1, b1)),
                f2_mul(a2, b0))
    return (c0, c1, c2)


def f6_mul_v(a):
    a0, a1, a2 = a
    return (f2_mul(XI, a2), a0, a1)


def f6_inv(a):
    a0, a1, a2 = a
    c0 = f2_sub(f2_sq(a0), f2_mul(XI, f2_mul(a1, a2)))
    c1 = f2_sub(f2_mul(XI, f2_sq(a2)), f2_mul(a0, a1))
    c2 = f2_sub(f2_sq(a1), f2_mul(a0, a2))
    norm = f2_add(f2_mul(a0, c0),
                  f2_mul(XI, f2_add(f2_mul(a1, c2), f2_mul(a2, c1))))
    invn = f2_inv(norm)
    return (f2_mul(c0, invn), f2_mul(c1, invn), f2_mul(c2, invn))


F12ZERO = (F6Z, F6Z)
F12ONE = (F6O, F6Z)
F12B = (((B, 0), F2Z, F2Z), F6Z)


def f12_add(a, b):
    return (f6_add(a[0], b[0]), f6_add(a[1], b[1]))


def f12_sub(a, b):
    return (f6_sub(a[0], b[0]), f6_sub(a[1], b[1]))


def f12_neg(a):
    return (f6_neg(a[0]), f6_neg(a[1]))


def f12_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    c0 = f6_add(f6_mul(a0, b0), f6_mul_v(f6_mul(a1, b1)))
    c1 = f6_add(f6_mul(a0, b1), f6_mul(a1, b0))
    return (c0, c1)


def f12_sq(a):
    return f12_mul(a, a)


def f12_inv(a):
    a0, a1 = a
    den = f6_sub(f6_mul(a0, a0), f6_mul_v(f6_mul(a1, a1)))
    invden = f6_inv(den)
    return (f6_mul(a0, invden), f6_neg(f6_mul(a1, invden)))


def f12_pow(a, e):
    r = F12ONE
    while e:
        if e & 1:
            r = f12_mul(r, a)
        a = f12_sq(a)
        e >>= 1
    return r


def f12_fp(x):
    return (((x % P, 0), F2Z, F2Z), F6Z)


def fp_sqrt(n):
    n %= P
    if n == 0:
        return 0
    if pow(n, (P - 1) // 2, P) != 1:
        return None
    return pow(n, (P + 1) // 4, P)


def f2_sqrt(z):
    a, b = z
    if a == 0 and b == 0:
        return F2Z
    norm = (a * a + b * b) % P
    if norm == 0 or pow(norm, (P - 1) // 2, P) != 1:
        return None
    n0 = fp_sqrt(norm)
    inv2 = (P + 1) // 2
    chosen = None
    for n in (n0, (-n0) % P):
        x2 = ((n + a) * inv2) % P
        y2 = ((n - a) * inv2) % P
        x_ok = x2 == 0 or pow(x2, (P - 1) // 2, P) == 1
        y_ok = y2 == 0 or pow(y2, (P - 1) // 2, P) == 1
        if x_ok and y_ok:
            chosen = (n, x2, y2)
            break
    if chosen is None:
        return None
    n, x2, y2 = chosen
    x = 0 if x2 == 0 else fp_sqrt(x2)
    if x is None:
        return None
    if x != 0:
        y = b * pow((2 * x) % P, -1, P) % P
    else:
        y = fp_sqrt(y2)
        if y is None:
            return None
    for yy in (y, (-y) % P):
        if f2_sq((x, yy)) == z:
            return (x, yy)
    return None


# ---------- twist E'(Fp2) and E(Fp12) ----------
BT = f2_mul((B, 0), XI)
INV_XI = f2_inv(XI)


def e2_add(A, Bp):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if f2_add(y1, y2) == F2Z:
            return None
        lam = f2_mul(f2_mul((3, 0), f2_sq(x1)),
                     f2_inv(f2_mul((2, 0), y1)))
    else:
        lam = f2_mul(f2_sub(y2, y1), f2_inv(f2_sub(x2, x1)))
    x3 = f2_sub(f2_sub(f2_sq(lam), x1), x2)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3)), y1)
    return (x3, y3)


def e2_neg(A):
    return None if A is None else (A[0], f2_neg(A[1]))


def e2_mul(k, A):
    if k < 0:
        A = e2_neg(A)
        k = -k
    r = None
    q = A
    while k:
        if k & 1:
            r = e2_add(r, q)
        q = e2_add(q, q)
        k >>= 1
    return r


def twist_to_fp12(A):
    if A is None:
        return None
    x, y = A
    xc = f2_mul(x, INV_XI)
    yc = f2_mul(y, INV_XI)
    X = ((F2Z, F2Z, xc), F6Z)
    Y = (F6Z, (F2Z, yc, F2Z))
    return (X, Y)


def e12_add(A, Bp):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if f12_add(y1, y2) == F12ZERO:
            return None
        lam = f12_mul(f12_mul(f12_fp(3), f12_sq(x1)),
                      f12_inv(f12_mul(f12_fp(2), y1)))
    else:
        lam = f12_mul(f12_sub(y2, y1), f12_inv(f12_sub(x2, x1)))
    x3 = f12_sub(f12_sub(f12_sq(lam), x1), x2)
    y3 = f12_sub(f12_mul(lam, f12_sub(x1, x3)), y1)
    return (x3, y3)


def e12_neg(A):
    return None if A is None else (A[0], f12_neg(A[1]))


def e12_mul(k, A):
    if k < 0:
        A = e12_neg(A)
        k = -k
    r = None
    q = A
    while k:
        if k & 1:
            r = e12_add(r, q)
        q = e12_add(q, q)
        k >>= 1
    return r


def line_eval(T, Rp, Qp):
    xT, yT = T
    xR, yR = Rp
    if xT == xR:
        if f12_add(yT, yR) == F12ZERO:
            return f12_sub(Qp[0], xT)
        num = f12_mul(f12_fp(3), f12_sq(xT))
        den = f12_mul(f12_fp(2), yT)
    else:
        num = f12_sub(yR, yT)
        den = f12_sub(xR, xT)
    lam = f12_mul(num, f12_inv(den))
    return f12_sub(f12_sub(Qp[1], yT),
                   f12_mul(lam, f12_sub(Qp[0], xT)))


def tate_miller(Pp, Qp, m):
    T = Pp
    f = F12ONE
    for bit in bin(m)[3:]:
        l = line_eval(T, T, Qp)
        T = e12_add(T, T)
        f = f12_mul(f12_mul(f, f), l)
        if bit == "1":
            l = line_eval(T, Pp, Qp)
            T = e12_add(T, Pp)
            f = f12_mul(f, l)
    return f


FINAL_EXP = (P ** 12 - 1) // R


def tate_pairing(Pp, Qp):
    return f12_pow(tate_miller(Pp, Qp, R), FINAL_EXP)


def dlog_mu(base, target, order):
    cur = F12ONE
    for k in range(order):
        if cur == target:
            return k
        cur = f12_mul(cur, base)
    return None


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    # Part 1: enumerate BN prime-pair seeds
    seeds = []
    for u in range(-200, 201):
        if u == 0:
            continue
        pv = bn_p(u)
        rv = bn_r(u)
        if pv > 0 and is_probable_prime(pv) and is_probable_prime(rv):
            s_abs = abs(6 * u + 2)
            c_r = ceil_log2(rv)
            c_s = ceil_log2(s_abs)
            seeds.append((u, pv, rv, c_r, c_s, c_r / c_s))
    bn254_u = 4965661367192848881
    bn254_p = bn_p(bn254_u)
    bn254_r = bn_r(bn254_u)
    bn254_ok = is_probable_prime(bn254_p) and is_probable_prime(bn254_r)
    bn254_ratio = ceil_log2(bn254_r) / ceil_log2(abs(6 * bn254_u + 2))

    ge50 = [s for s in seeds if abs(s[0]) >= 50]
    fails = [s for s in ge50 if s[5] < 3.5]
    ratio_all_ok = len(fails) == 0
    min_ratio = min(s[5] for s in ge50) if ge50 else 0.0
    max_ratio = max(s[5] for s in ge50) if ge50 else 0.0
    print(
        "| u | p | r | ceil log2 r | ceil log2 |6u+2| | ratio |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    for u, pv, rv, cr, cs, ratio in seeds:
        marker = " FAIL" if (abs(u) >= 50 and ratio < 3.5) else ""
        print(f"| {u} | {pv} | {rv} | {cr} | {cs} | {ratio:.4f}{marker} |",
              file=sys.stderr)
    print(
        f"BN254 u={bn254_u}: p,r probable primes={bn254_ok}, ratio={bn254_ratio:.6f}",
        file=sys.stderr,
    )
    print(
        f"|u|>=50 seeds={len(ge50)}, ratio>=3.5 failures={len(fails)}, "
        f"min={min_ratio:.6f}, max={max_ratio:.6f}",
        file=sys.stderr,
    )

    # Part 2: full Fp12 Tate pairing on smallest prime-pair BN curve u=-1
    smallest = min(seeds, key=lambda s: s[1])
    if smallest[0] != -1 or smallest[1] != P or smallest[2] != R:
        violations += 1
    xi_ns = f2_pow(XI, (P * P - 1) // 2) != F2O
    xi_nc = f2_pow(XI, (P * P - 1) // 3) != F2O
    if not (xi_ns and xi_nc):
        violations += 1

    # enumerate twist E'(Fp2) order and find G2 of order R
    f2_pts = [(a, b) for a in range(P) for b in range(P)]
    twist_order = 1
    for x in f2_pts:
        rhs = f2_add(f2_mul(f2_sq(x), x), BT)
        y = f2_sqrt(rhs)
        if y is not None:
            twist_order += 1 if y == F2Z else 2
    g2 = None
    for x in f2_pts:
        rhs = f2_add(f2_mul(f2_sq(x), x), BT)
        y = f2_sqrt(rhs)
        if y is not None and twist_order % R == 0:
            cand = e2_mul(twist_order // R, (x, y))
            if cand is not None and e2_mul(R, cand) is None:
                g2 = cand
                break
    if g2 is None or twist_order != R * 25:
        violations += 1
    Qt = twist_to_fp12(g2)

    # find G1 on E_b(Fp) of exact order R
    def fp_add(A, Bp):
        if A is None:
            return Bp
        if Bp is None:
            return A
        x1, y1 = A
        x2, y2 = Bp
        if x1 == x2:
            if (y1 + y2) % P == 0:
                return None
            lam = (3 * x1 * x1) * pow(2 * y1 % P, -1, P) % P
        else:
            lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
        x3 = (lam * lam - x1 - x2) % P
        y3 = (lam * (x1 - x3) - y1) % P
        return (x3, y3)

    def fp_mul(k, A):
        r = None
        q = A
        while k:
            if k & 1:
                r = fp_add(r, q)
            q = fp_add(q, q)
            k >>= 1
        return r

    G1_aff = None
    for x in range(P):
        rhs = (x * x * x + B) % P
        y = fp_sqrt(rhs)
        if y is not None and y != 0:
            pt = (x, y)
            if fp_mul(R - 1, pt) == (x, (-y) % P):
                G1_aff = pt
                break
    if G1_aff is None or fp_mul(R, G1_aff) is not None:
        violations += 1
    G1 = (f12_fp(G1_aff[0]), f12_fp(G1_aff[1]))
    if not (f12_mul(G1[1], G1[1]) ==
            f12_add(f12_mul(f12_sq(G1[0]), G1[0]), F12B)):
        violations += 1
    if not (f12_mul(Qt[1], Qt[1]) ==
            f12_add(f12_mul(f12_sq(Qt[0]), Qt[0]), F12B)):
        violations += 1

    base_e = tate_pairing(G1, Qt)
    nondeg_ok = (base_e != F12ONE and f12_pow(base_e, R) == F12ONE)
    if not nondeg_ok:
        violations += 1

    bil_ok = 0
    for _ in range(BIL_TRIALS):
        a = rng.randrange(1, R)
        b = rng.randrange(1, R)
        Pa = e12_mul(a, G1)
        Qb = e12_mul(b, Qt)
        eab = tate_pairing(Pa, Qb)
        if eab == f12_pow(base_e, (a * b) % R):
            bil_ok += 1
        else:
            violations += 1

    mov_ok = 0
    for _ in range(MOV_TRIALS):
        k_true = rng.randrange(1, R)
        Qk_aff = fp_mul(k_true, G1_aff)
        Qk = (f12_fp(Qk_aff[0]), f12_fp(Qk_aff[1]))
        # MOV: e([k]G1, Qt) = e(G1, Qt)^k; solve directly from Qk
        hk = tate_pairing(Qk, Qt)
        k_rec = dlog_mu(base_e, hk, R)
        if k_rec == k_true and hk == f12_pow(base_e, k_true):
            mov_ok += 1
        else:
            violations += 1

    # Overall hypothesis: ratio universal bound AND pairing/MOV checks
    ratio_claim = ratio_all_ok
    pairing_claim = (nondeg_ok and bil_ok == BIL_TRIALS
                     and mov_ok == MOV_TRIALS)
    hypothesis_holds = ratio_claim and pairing_claim
    if not pairing_claim:
        violations += 1
    failed_summary = ";".join(
        f"u={s[0]}:ratio={s[5]:.4f}" for s in fails
    )

    print(
        f"Pairing on u=-1 p={P} r={R}: nondeg={nondeg_ok}, "
        f"bilinear={bil_ok}/{BIL_TRIALS}, MOV={mov_ok}/{MOV_TRIALS}",
        file=sys.stderr,
    )
    out = {
        "task": "T-8843",
        "seed": SEED,
        "seeds_count": len(seeds),
        "bn254_probable_prime_ok": bn254_ok,
        "bn254_ratio": round(bn254_ratio, 6),
        "ratio_abs_u_ge50_count": len(ge50),
        "ratio_abs_u_ge50_fail_count": len(fails),
        "ratio_abs_u_ge50_min": round(min_ratio, 6),
        "ratio_abs_u_ge50_max": round(max_ratio, 6),
        "ratio_all_ge50_ge35_ok": ratio_all_ok,
        "ratio_fail_summary": failed_summary,
        "smallest_seed_u": smallest[0],
        "smallest_seed_p": smallest[1],
        "smallest_seed_r": smallest[2],
        "xi_non_square_ok": xi_ns,
        "xi_non_cube_ok": xi_nc,
        "twist_order": twist_order,
        "g1_on_curve_ok": True,
        "g2_found_ok": g2 is not None,
        "pairing_non_degenerate_ok": nondeg_ok,
        "bilinear_trials": BIL_TRIALS,
        "bilinear_ok": bil_ok,
        "mov_trials": MOV_TRIALS,
        "mov_ok": mov_ok,
        "ratio_claim_ok": ratio_claim,
        "pairing_claim_ok": pairing_claim,
        "no_ecdlp_security_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": pairing_claim and violations == 0,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8843 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
