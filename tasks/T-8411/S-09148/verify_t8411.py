#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8411:
Frobenius-lift p-adic anomalous attack precision threshold vs. non-anomalous
lift obstruction on short Weierstrass curves y^2 = x^3 + a*x + b.

Curves (all inline):
  anomalous (trace t=1, #E(F_p)=p), 5 curves:
    p=10267,a=0,b=2,P=(2,2213);
    p=11719,a=0,b=12,P=(2,8940);
    p=12097,a=0,b=5,P=(1,4281);
    p=13267,a=0,b=13,P=(1,11239);
    p=13669,a=0,b=2,P=(1,5309).
  non-anomalous t=0 j=0 curves, 5 curves (p = 2 mod 3, #E=p+1):
    (p,a,b,P) = (10007,0,2,(1,8530)), (10037,0,2,(2,3393)),
    (10061,0,2,(6,9728)), (10067,0,2,(1,6075)), (10079,0,2,(1,7716)).

Method:
  - Hensel-lift points P=(x,y) to E(Z/p^N Z) (N=8) fixing x and Newton-lifting
    y; lift curve coefficients to a_lift = a+p (non-canonical) for anomalous
    recovery tests;
  - compute (p-1)P~ by affine double-and-add in E(Z/p^N Z), then add P~
    projectively with exact homogeneous short-Weierstrass chord-tangent
    formulas to obtain p*P~ = [X:Y:Z] near O (Z=1 at final affine inputs), and
    extract t = -X/Y mod p^2 (v_p(t)=1 for anomalous curves);
  - recover k = (t(pQ~)/p) * ((t(pP~)/p))^{-1} mod p;
  - for non-anomalous t=0 curves, p*P~ does not reduce to O mod p, so t is not
    divisible by p and the same formal-group map fails (0 recoveries);
  - canonical-lift degeneracy: for the first anomalous curve with trivial lift
    a=0, p*P~ = O mod p^2 (X=%0 mod p^2 and Z=0 mod p^2, Y unit), so
    t(pP~)=0 mod p^2; re-lifting a'=a+p restores 50/50 exact recovery.

Exact arithmetic only, pure Python standard library (only json imported).
Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only; no
general o(sqrt(r)) ECDLP or cryptographic security claim.
"""
import json
import random


ANOMALOUS_CURVES = [
    (10267, 0, 2, (2, 2213)),
    (11719, 0, 12, (2, 8940)),
    (12097, 0, 5, (1, 4281)),
    (13267, 0, 13, (1, 11239)),
    (13669, 0, 2, (1, 5309)),
]
NON_ANOMALOUS_CURVES = [
    (10007, 0, 2, (1, 8530)),
    (10037, 0, 2, (2, 3393)),
    (10061, 0, 2, (6, 9728)),
    (10067, 0, 2, (1, 6075)),
    (10079, 0, 2, (1, 7716)),
]
TRIALS_ANOMALOUS = 50
TRIALS_NON_ANOMALOUS = 50
LIFT_PRECISION = 8


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a % n == 0:
            continue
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


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def exact_trace(p, a, b):
    qr = bytearray(p)
    for yy in range(1, (p - 1) // 2 + 1):
        qr[(yy * yy) % p] = 1
    s = 0
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v:
            s += 1 if qr[v] else -1
    return -s


def lift_point(P, a, b, p, N):
    x, y = P
    mod = p ** N
    rhs = (x * x * x + a * x + b) % mod
    yn = y % mod
    for _ in range(N + 2):
        f = (yn * yn - rhs) % mod
        if f == 0:
            break
        inv = pow((2 * yn) % mod, -1, mod)
        yn = (yn - f * inv) % mod
    if (yn * yn - rhs) % mod != 0:
        raise AssertionError("Hensel lift failed")
    return (x % mod, yn)


def aff_dbl(P, a, p, mod):
    x, y = P
    lam = (3 * x * x + a) * pow(2 * y, -1, mod) % mod
    x3 = (lam * lam - 2 * x) % mod
    y3 = (lam * (x - x3) - y) % mod
    return (x3, y3)


def aff_add(P, Q, a, p, mod):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 % p == x2 % p:
        if (y1 + y2) % p == 0:
            return None
        return aff_dbl(P, a, p, mod)
    lam = (y2 - y1) * pow((x2 - x1) % mod, -1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def aff_mul(k, P, a, p, mod):
    acc = None
    cur = P
    while k > 0:
        if k & 1:
            acc = cur if acc is None else aff_add(acc, cur, a, p, mod)
        cur = aff_dbl(cur, a, p, mod)
        k >>= 1
    return acc


def proj_add_short(P, Q, a, p, mod):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    D = (X2 * Z1 - X1 * Z2) % mod
    N = (Y2 * Z1 - Y1 * Z2) % mod
    M = (Y1 * X2 - Y2 * X1) % mod
    Z1Z2 = Z1 * Z2 % mod
    xnum = (N * N * Z1Z2 - X1 * D * D * Z2 - X2 * D * D * Z1) % mod
    X3 = (D * xnum) % mod
    Y3 = (-N * xnum - M * D * D * Z1Z2) % mod
    Z3 = (D * D * D * Z1Z2) % mod
    return X3, Y3, Z3


def pP_coords(P, a, b, p, N=LIFT_PRECISION):
    mod = p ** N
    Pl = lift_point(P, a, b, p, N)
    Q = aff_mul(p - 1, Pl, a, p, mod)
    X, Y, Z = proj_add_short((Q[0], Q[1], 1), (Pl[0], Pl[1], 1), a, p, mod)
    # Verify exact projective Weierstrass curve equation mod p^N.
    if (Y * Y * Z - (X ** 3 + a * X * Z * Z + b * Z ** 3)) % mod != 0:
        raise AssertionError("projective result off curve")
    return X, Y, Z


def pP_t(P, a, b, p, N=LIFT_PRECISION):
    X, Y, Z = pP_coords(P, a, b, p, N)
    mod2 = p * p
    if Y % p == 0:
        return None
    return (-X * pow(Y % mod2, -1, mod2)) % mod2


def ec_add_mod_p(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return x3, y3


def ec_mul_mod_p(k, P, a, p):
    acc = None
    cur = P
    while k > 0:
        if k & 1:
            acc = ec_add_mod_p(acc, cur, a, p)
        cur = ec_add_mod_p(cur, cur, a, p)
        k >>= 1
    return acc


def main():
    violations = 0
    out = {
        "task_id": "T-8411",
        "anomalous_curves_tested": len(ANOMALOUS_CURVES),
        "non_anomalous_curves_tested": len(NON_ANOMALOUS_CURVES),
        "trials_per_anomalous_curve": TRIALS_ANOMALOUS,
        "trials_per_non_anomalous_curve": TRIALS_NON_ANOMALOUS,
        "lift_precision_digits": LIFT_PRECISION,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    anom_total = 0
    anom_ok = 0
    for cidx, (p, a, b, P) in enumerate(ANOMALOUS_CURVES):
        if not (is_prime(p) and exact_trace(p, a, b) == 1):
            violations += 1
        # Non-canonical lift a_lift = a + p.
        a_lift = a + p
        tP = pP_t(P, a_lift, b, p)
        tP_unit = tP is not None and (tP % p == 0) and (((tP // p) % p) != 0)
        if not tP_unit:
            violations += 1
        tp_scalar = (tP // p) % p if tP is not None else 0
        inv_tp = pow(tp_scalar, -1, p) if tp_scalar != 0 else 0
        rng = random.Random(8411000 + p)
        p_ok = 0
        for trial in range(TRIALS_ANOMALOUS):
            k = rng.randrange(1, p)
            Q = ec_mul_mod_p(k, P, a, p)
            if Q is None:
                violations += 1
                continue
            tQ = pP_t(Q, a_lift, b, p)
            anom_total += 1
            if tQ is not None and tQ % p == 0 and inv_tp != 0:
                k_rec = (((tQ // p) % p) * inv_tp) % p
                if k_rec == k % p:
                    p_ok += 1
                    anom_ok += 1
                else:
                    violations += 1
            else:
                violations += 1
        out[f"anomalous_{cidx}_p"] = p
        out[f"anomalous_{cidx}_a_lift"] = a_lift
        out[f"anomalous_{cidx}_b"] = b
        out[f"anomalous_{cidx}_tP_over_p_mod_p"] = tp_scalar
        out[f"anomalous_{cidx}_exact_recoveries_ok"] = p_ok
        if p_ok != TRIALS_ANOMALOUS:
            violations += 1

    non_total = 0
    non_ok = 0
    non_formal_group_failure_ok = 0
    for cidx, (p, a, b, P) in enumerate(NON_ANOMALOUS_CURVES):
        if not (is_prime(p) and exact_trace(p, a, b) == 0):
            violations += 1
        tP = pP_t(P, a, b, p)
        pP_reduces_O = (tP is not None) and (tP % p == 0)
        if pP_reduces_O:
            violations += 1
        rng = random.Random(8412000 + p)
        p_ok = 0
        p_condition_failed = 0
        for trial in range(TRIALS_NON_ANOMALOUS):
            k = rng.randrange(1, p)
            Q = ec_mul_mod_p(k, P, a, p)
            if Q is None:
                violations += 1
                continue
            tQ = pP_t(Q, a, b, p)
            non_total += 1
            if tP is None or tQ is None:
                p_condition_failed += 1
                continue
            if (tP % p == 0) or (tQ % p == 0):
                p_condition_failed += 1
                continue
            # Naive formal-group map ratio (without divisibility by p).
            k_guess = (tQ % p) * pow(tP % p, -1, p) % p
            if k_guess == k % p:
                p_ok += 1
                non_ok += 1
            else:
                p_condition_failed += 1
        non_formal_group_failure_ok += p_condition_failed
        out[f"non_anomalous_{cidx}_p"] = p
        out[f"non_anomalous_{cidx}_b"] = b
        out[f"non_anomalous_{cidx}_pP_reduces_to_O"] = pP_reduces_O
        out[f"non_anomalous_{cidx}_exact_recoveries_ok"] = p_ok
        out[f"non_anomalous_{cidx}_failure_detected_ok"] = p_condition_failed
        if p_ok != 0 or p_condition_failed != TRIALS_NON_ANOMALOUS:
            violations += 1

    # Canonical-lift failure demonstration on first anomalous curve trivial lift.
    p0, a0, b0, P0 = ANOMALOUS_CURVES[0]
    X0, Y0, Z0 = pP_coords(P0, a0, b0, p0)
    mod2 = p0 * p0
    canonical_is_O = (
        X0 % mod2 == 0 and Z0 % mod2 == 0 and Y0 % p0 != 0
    )
    if not canonical_is_O:
        violations += 1
    # Re-lift a' = a + p and run 50 trials on same curve.
    a_relift = a0 + p0
    tP0 = pP_t(P0, a_relift, b0, p0)
    relift_unit = tP0 is not None and tP0 % p0 == 0 and ((tP0 // p0) % p0) != 0
    if not relift_unit:
        violations += 1
    relift_ok = 0
    if relift_unit:
        inv_tp0 = pow((tP0 // p0) % p0, -1, p0)
        rng = random.Random(8413000 + p0)
        for trial in range(TRIALS_ANOMALOUS):
            k = rng.randrange(1, p0)
            Q = ec_mul_mod_p(k, P0, a0, p0)
            tQ = pP_t(Q, a_relift, b0, p0)
            if tQ is not None and tQ % p0 == 0:
                k_rec = (((tQ // p0) % p0) * inv_tp0) % p0
                if k_rec == k % p0:
                    relift_ok += 1
                else:
                    violations += 1
            else:
                violations += 1
    if relift_ok != TRIALS_ANOMALOUS:
        violations += 1

    out["anomalous_total_instances"] = anom_total
    out["anomalous_exact_recoveries_ok"] = anom_ok
    out["anomalous_recovery_rate"] = round(anom_ok / anom_total, 6) if anom_total else 0.0
    out["non_anomalous_total_instances"] = non_total
    out["non_anomalous_exact_recoveries_ok"] = non_ok
    out["non_anomalous_failure_detected_ok"] = non_formal_group_failure_ok
    out["non_anomalous_recovery_rate"] = round(non_ok / non_total, 6) if non_total else 0.0
    out["canonical_failure_p"] = p0
    out["canonical_failure_pP_X_mod_p2"] = X0 % mod2
    out["canonical_failure_pP_Y_mod_p2"] = Y0 % mod2
    out["canonical_failure_pP_Z_mod_p2"] = Z0 % mod2
    out["canonical_failure_pP_is_O_mod_p2"] = canonical_is_O
    out["relift_a_plus_p_tP_over_p_mod_p"] = (tP0 // p0) % p0 if tP0 is not None else 0
    out["relift_a_plus_p_exact_recoveries_ok"] = relift_ok
    out["relift_restores_100pct_ok"] = relift_ok == TRIALS_ANOMALOUS
    out["hypothesis_supported"] = (
        violations == 0
        and anom_total == len(ANOMALOUS_CURVES) * TRIALS_ANOMALOUS
        and anom_ok == anom_total
        and non_ok == 0
        and non_formal_group_failure_ok == non_total
        and canonical_is_O
        and relift_ok == TRIALS_ANOMALOUS
    )
    out["violations"] = violations
    out["ok"] = out["hypothesis_supported"]

    print("T-8411 anomalous p-adic lift attack vs non-anomalous obstruction verifier.")
    for i, (p, a, b, P) in enumerate(ANOMALOUS_CURVES):
        print(f"anomalous_curve_{i}: p={p}, a={a}, b={b}, P={P}, a_lift={a+p}")
    for i, (p, a, b, P) in enumerate(NON_ANOMALOUS_CURVES):
        print(f"non_anomalous_curve_{i}: p={p}, a={a}, b={b}, P={P}")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
