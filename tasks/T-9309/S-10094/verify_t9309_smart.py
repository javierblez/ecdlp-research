#!/usr/bin/env python3
"""Deterministic pure-stdlib end-to-end Smart's p-adic attack verifier for T-9309:
Constructs 3 certified prime-order anomalous curves E / F_p : y^2 = x^3 + b with
#E(F_p) = p across 6-bit (p=61), 32-bit, and 64-bit primes (via the exact j=0
anomalous locus 4*p - 1 = 3*v^2), lifts to Z/p^2Z, computes the formal-group
logarithm phi_p(Q) = (-X([p]Q~)/Y([p]Q~))/p mod p, and breaks 30 uniform ECDLP
instances in polynomial time O(log p) verifying 30/30 exact [n]P = Q.
"""

import json
import random
import sys
import time

SEED = 9309
TARGETS_PER_CURVE = 10


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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


def sqrt_mod_p(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add_mod(P, Q, a: int, mod: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % mod, -1, mod)) % mod
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % mod, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def ec_mul_mod(k: int, P, a: int, mod: int):
    """Unreduced binary double-and-add scalar multiplication."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_mod(R, Q, a, mod)
        Q = ec_add_mod(Q, Q, a, mod)
        k >>= 1
    return R


def proj_add_mod(P, Q, a: int, b: int, mod: int):
    """Complete-on-non-singular projective addition (Renes-Costello-Batina 2015,
    exception-free over Z/p^2Z even when points reduce to the same point mod p!)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % mod

    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = (X1 + Y1) % mod
    t4 = (X2 + Y2) % mod
    t3 = (t3 * t4) % mod
    t4 = (t0 + t1) % mod
    t3 = (t3 - t4) % mod
    t4 = (X1 + Z1) % mod
    t5 = (X2 + Z2) % mod
    t4 = (t4 * t5) % mod
    t5 = (t0 + t2) % mod
    t4 = (t4 - t5) % mod
    t5 = (Y1 + Z1) % mod
    X3 = (Y2 + Z2) % mod
    t5 = (t5 * X3) % mod
    X3 = (t1 + t2) % mod
    t5 = (t5 - X3) % mod
    Z3 = (a * t4) % mod
    X3 = (b3 * t2) % mod
    Z3 = (X3 + Z3) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (t0 + t0) % mod
    t1 = (t1 + t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (t0 - t2) % mod
    t2 = (a * t2) % mod
    t4 = (t4 + t2) % mod
    t0 = (t1 * t4) % mod
    Y3 = (Y3 + t0) % mod
    t0 = (t5 * t4) % mod
    X3 = (t3 * X3) % mod
    X3 = (X3 - t0) % mod
    t0 = (t3 * t1) % mod
    Z3 = (t5 * Z3) % mod
    Z3 = (Z3 + t0) % mod
    return (X3, Y3, Z3)


def proj_mul_mod(k: int, P, a: int, b: int, mod: int):
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = proj_add_mod(R, Q, a, b, mod)
        Q = proj_add_mod(Q, Q, a, b, mod)
        k >>= 1
    return R


def hensel_lift_point(Pt, a_lift: int, b_lift: int, p: int):
    """Hensel-lift affine point Pt=(x0, y0) on E/F_p to E_lift(Z/p^2Z)."""
    x0, y0 = Pt
    p2 = p * p
    # Solve (y0 + p*t)^2 == x0^3 + a_lift*x0 + b_lift (mod p^2)
    res = (x0 * x0 * x0 + a_lift * x0 + b_lift - y0 * y0) % p2
    assert res % p == 0
    t = ((res // p) * pow((2 * y0) % p, -1, p)) % p
    y_lift = (y0 + p * t) % p2
    assert (y_lift * y_lift - (x0 * x0 * x0 + a_lift * x0 + b_lift)) % p2 == 0
    return (x0 % p2, y_lift, 1)


def smart_formal_log(Pt, a_lift: int, b_lift: int, p: int) -> int:
    """Compute Smart's formal-group logarithm psi_p(Pt) in F_p via [p]Pt~ in E_lift(Z/p^2Z)."""
    p2 = p * p
    P_lift = hensel_lift_point(Pt, a_lift, b_lift, p)
    X, Y, Z = proj_mul_mod(p, P_lift, a_lift, b_lift, p2)
    # Since #E(F_p) = p, [p]Pt == O mod p, so X == 0 (mod p), Z == 0 (mod p), Y != 0 (mod p).
    # In projective coordinates on E_1(Z/p^2Z), formal-group parameter z = -X / Y (mod p^2) in p*Z/p^2Z!
    assert X % p == 0 and Z % p == 0 and Y % p != 0
    z_mod_p2 = ((-X) * pow(Y, -1, p2)) % p2
    assert z_mod_p2 % p == 0
    return (z_mod_p2 // p) % p


def find_anomalous_j0_curve(v_start: int):
    """Find prime p = (3*v^2 + 1) // 4 (exact anomalous j=0 locus 4p - 1 = 3v^2)
    and b in [1..50] with certified #E(F_p) = p (unreduced [p]P = O, P != O, Hasse unique)."""
    v = v_start if v_start % 2 == 1 else v_start + 1
    while True:
        if (3 * v * v + 1) % 4 == 0:
            p = (3 * v * v + 1) // 4
            if p > 13 and is_prime(p):
                for b in range(1, 50):
                    pts = []
                    x = 1
                    while len(pts) < 3:
                        rhs = (x * x * x + b) % p
                        y = sqrt_mod_p(rhs, p)
                        if y is not None and y != 0:
                            pts.append((x, y))
                        x += 1
                    if all(ec_mul_mod(p, pt, 0, p) is None for pt in pts):
                        # Hasse uniqueness: prime p > 4*sqrt(p) for p > 16 certifies #E(F_p) = p!
                        assert p > 16
                        return p, b, pts[0]
        v += 2


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 3 certified anomalous curves: 6-bit (p=61), 32-bit, and 64-bit!
    v_starts = [
        ("b6", 9),
        ("b32", 75601),
        ("b64", 4956700001),
    ]
    total_solved = 0
    total_lift_indep = 0
    total_hom_checks = 0
    flat = {}

    for tag, v0 in v_starts:
        p, b, P = find_anomalous_j0_curve(v0)
        # Non-canonical lift to Z/p^2Z: a_lift = p, b_lift = b + p (guarantees non-canonical lift)
        a_lift = p
        b_lift = b + p
        logP = smart_formal_log(P, a_lift, b_lift, p)
        if logP == 0:
            # Try another non-canonical lift
            a_lift = 2 * p
            b_lift = b + 3 * p
            logP = smart_formal_log(P, a_lift, b_lift, p)
        assert logP != 0
        inv_logP = pow(logP, -1, p)

        # Verify homomorphism property smartLog(Q1 + Q2) == smartLog(Q1) + smartLog(Q2) mod p
        for _ in range(5):
            n1 = rng.randrange(1, p)
            n2 = rng.randrange(1, p)
            if (n1 + n2) % p == 0:
                continue
            Q1 = ec_mul_mod(n1, P, 0, p)
            Q2 = ec_mul_mod(n2, P, 0, p)
            Q12 = ec_add_mod(Q1, Q2, 0, p)
            l1 = smart_formal_log(Q1, a_lift, b_lift, p)
            l2 = smart_formal_log(Q2, a_lift, b_lift, p)
            l12 = smart_formal_log(Q12, a_lift, b_lift, p)
            total_hom_checks += 1
            if l12 != (l1 + l2) % p:
                violations += 1

        # Verify lift independence: changing the point lift x -> x + p*dx leaves smartLog unchanged
        Q_test = ec_mul_mod(rng.randrange(1, p), P, 0, p)
        p2 = p * p
        x0, y0 = Q_test
        # Perturb x0 -> x0 + p, re-solve y mod p^2 on the same lifted curve
        x_alt = (x0 + p) % p2
        res_alt = (x_alt**3 + a_lift * x_alt + b_lift - y0 * y0) % p2
        assert res_alt % p == 0
        t_alt = ((res_alt // p) * pow((2 * y0) % p, -1, p)) % p
        y_alt = (y0 + p * t_alt) % p2
        X_a, Y_a, Z_a = proj_mul_mod(p, (x_alt, y_alt, 1), a_lift, b_lift, p2)
        log_alt = ((((-X_a) * pow(Y_a, -1, p2)) % p2) // p) % p
        log_orig = smart_formal_log(Q_test, a_lift, b_lift, p)
        if log_alt == log_orig:
            total_lift_indep += 1
        else:
            violations += 1

        # Break TARGETS_PER_CURVE uniform ECDLP instances via Smart's p-adic attack!
        solved_k = 0
        for _ in range(TARGETS_PER_CURVE):
            n_true = rng.randrange(1, p)
            Q = ec_mul_mod(n_true, P, 0, p)
            logQ = smart_formal_log(Q, a_lift, b_lift, p)
            n_rec = (logQ * inv_logP) % p
            if n_rec == n_true and ec_mul_mod(n_rec, P, 0, p) == Q:
                solved_k += 1
                total_solved += 1
            else:
                violations += 1

        flat[f"{tag}_p"] = str(p) if p > (1 << 53) - 1 else p
        flat[f"{tag}_bits"] = p.bit_length()
        flat[f"{tag}_b"] = b
        flat[f"{tag}_solved"] = solved_k
        print(
            f"[{tag}] p={p} ({p.bit_length()}-bit) b={b} logP={logP} solved={solved_k}/{TARGETS_PER_CURVE}",
            file=sys.stderr,
        )

    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t9309_smart] solved={total_solved}/{3*TARGETS_PER_CURVE} "
        f"hom_checks={total_hom_checks} lift_indep={total_lift_indep}/3 elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9309",
        "seed": SEED,
        "curves_tested": len(v_starts),
        "total_targets": len(v_starts) * TARGETS_PER_CURVE,
        "total_solved": total_solved,
        "homomorphism_checks": total_hom_checks,
        "lift_independence_passed": total_lift_indep,
        "violations": violations,
        "ok": (
            violations == 0
            and total_solved == len(v_starts) * TARGETS_PER_CURVE
            and total_lift_indep == len(v_starts)
        ),
    }
    result.update(flat)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
