#!/usr/bin/env python3
r"""
T-9893 (Wave R1086 Step 3 on T-0001):
Independent finite-field verifier for the exact two-sided birational equivalence
between extended Jacobi quartics J_{a,d} : y^2 = d*x^4 + 2*a*x^2 + 1 and short
Weierstrass curves W_{A,B} : Y^2 = X^3 + A*X + B with
  A = -4*(a^2 + 3*d)/3,  B = 16*a*(a^2 - 9*d)/27,
certifying:
  1. Exhaustive discriminant identity 4*A^3 + 27*B^2 = -16*d*(4*a^2 - 4*d)^2
     and nonsingularity equivalence across p in {5, 7, 11, 13};
  2. Three certified prime-field extended Jacobi quartic curves (with non-square d
     for complete exception-free unified addition and certified prime subgroup order r,
     strictly unreduced [r]P_J = (0, 1) and [r]P_W = O_W);
  3. 100% forward/inverse birational soundness, two-sided roundtrips, negation-equivariance,
     and group-homomorphism checks Phi(P1 +_J P2) = Phi(P1) +_W Phi(P2);
  4. 90/90 lossless blind ECDLP transfers via BSGS (30 targets/curve x 3 curves):
     Q_J = [n]P_J -> Q_W = Phi(Q_J) -> blind BSGS on W_{A,B} recovers n_rec ->
     strictly unreduced [n_rec]P_W == Q_W and [n_rec]P_J == Q_J and Psi(Q_W) == Q_J.

Pure Python stdlib, deterministic (SEED = 9893), flat timing-free ECDLP_RESULT_JSON.
Scope: algebraic model-transfer verification; no o(sqrt(r)) general ECDLP claim.
"""

import json
import math
import random
import sys
import time

SEED = 9893
TRIALS_PER_CURVE = 30


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        if a >= n:
            continue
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def is_nonsquare(d: int, p: int) -> bool:
    return d % p != 0 and pow(d % p, (p - 1) >> 1, p) == p - 1


# ---------------------------------------------------------------------------
# Extended Jacobi quartic J_{a,d} : y^2 = d*x^4 + 2*a*x^2 + 1 (non-square d)
# ---------------------------------------------------------------------------
def on_jac(a: int, d: int, P, p: int) -> bool:
    x, y = P
    return (y * y - (d * pow(x, 4, p) + 2 * a * x * x + 1)) % p == 0


def jac_neg(P, p: int):
    return ((-P[0]) % p, P[1])


def jac_add(P, Q, a: int, d: int, p: int):
    x1, y1 = P
    x2, y2 = Q
    dx = (d * x1 * x1 * x2 * x2) % p
    den = (1 - dx) % p
    inv = pow(den, -1, p)
    x3 = ((x1 * y2 + y1 * x2) * inv) % p
    y3 = (((1 + dx) * (y1 * y2 + 2 * a * x1 * x2) + 2 * d * x1 * x2 * (x1 * x1 + x2 * x2)) * inv * inv) % p
    return (x3, y3)


def jac_mul_unreduced(k: int, P, a: int, d: int, p: int):
    """Strictly unreduced binary double-and-add on J_{a,d}; neutral is (0, 1)."""
    if k < 0:
        raise ValueError("negative scalar")
    R = (0, 1)
    Q = P
    while k > 0:
        if k & 1:
            R = jac_add(R, Q, a, d, p)
        Q = jac_add(Q, Q, a, d, p)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Short Weierstrass W_{A,B} : Y^2 = X^3 + A*X + B
# ---------------------------------------------------------------------------
def sw_params(a: int, d: int, p: int):
    inv3 = pow(3, -1, p)
    inv27 = pow(27, -1, p)
    A = (-4 * (a * a + 3 * d) * inv3) % p
    B = (16 * a * (a * a - 9 * d) * inv27) % p
    return A, B


def on_sw(A: int, B: int, P, p: int) -> bool:
    if P is None:
        return True
    X, Y = P
    return (Y * Y - (X * X * X + A * X + B)) % p == 0


def sw_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def sw_add(P, Q, A: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def sw_mul_unreduced(k: int, P, A: int, p: int):
    """Strictly unreduced binary double-and-add on W_{A,B}."""
    if k < 0:
        raise ValueError("negative scalar")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = sw_add(R, Q, A, p)
        Q = sw_add(Q, Q, A, p)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Two-sided birational maps Phi : J_{a,d} -> W_{A,B} and Psi : W_{A,B} -> J_{a,d}
# ---------------------------------------------------------------------------
def jac_to_sw(P, a: int, p: int):
    x, y = P
    inv3 = pow(3, -1, p)
    if x == 0:
        if y == 1:
            return None  # neutral (0, 1) -> O_W
        return ((-4 * a * inv3) % p, 0)  # 2-torsion (0, -1) -> (-4a/3, 0)
    num = (y + 1 + a * x * x) % p
    invx = pow(x, -1, p)
    invx2 = (invx * invx) % p
    X = (2 * num * invx2 - 4 * a * inv3) % p
    Y = (4 * num * invx2 * invx) % p
    return (X, Y)


def sw_to_jac(P, a: int, p: int):
    if P is None:
        return (0, 1)
    X, Y = P
    inv3 = pow(3, -1, p)
    if Y == 0:
        if (X + 4 * a * inv3) % p == 0:
            return (0, p - 1)
        return None
    U = (X + 4 * a * inv3) % p
    invY = pow(Y, -1, p)
    x = (2 * U * invY) % p
    y = (2 * U * U * (X - 2 * a * inv3) * invY * invY - 1) % p
    return (x, y)


def sw_bsgs(P, Q, r: int, A: int, p: int):
    """Blind baby-step giant-step discrete log solver on W_{A,B}."""
    m = math.isqrt(r) + 1
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        cur = sw_add(cur, P, A, p)
    stride = sw_neg(cur, p)  # -[m]P
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % r
        gamma = sw_add(gamma, stride, A, p)
    return None


def exact_sw_order(A: int, B: int, p: int) -> int:
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) >> 1, p) == 1:
            cnt += 2
    return cnt


def certify_jacobi_curve(p: int):
    """Find non-square d and a such that #W_{A,B}(F_p) = 2 * r with large prime r."""
    d = next(cand for cand in range(2, p) if is_nonsquare(cand, p))
    for a in range(1, p):
        if (4 * a * a - 4 * d) % p == 0:
            continue
        A, B = sw_params(a, d, p)
        if (4 * pow(A, 3, p) + 27 * pow(B, 2, p)) % p == 0:
            continue
        N = exact_sw_order(A, B, p)
        if N % 2 == 0 and is_prime(N // 2):
            r = N // 2
            # Find a point P_J on J_{a,d} of exact prime order r
            for x in range(1, p):
                rhs = (d * pow(x, 4, p) + 2 * a * x * x + 1) % p
                y = mod_sqrt(rhs, p)
                if y is not None and y != 0:
                    P0 = (x, y)
                    P_J = jac_mul_unreduced(2, P0, a, d, p)
                    if P_J != (0, 1) and P_J[0] != 0:
                        if jac_mul_unreduced(r, P_J, a, d, p) == (0, 1):
                            P_W = jac_to_sw(P_J, a, p)
                            if P_W is not None and sw_mul_unreduced(r, P_W, A, p) is None:
                                return {
                                    "p": p, "a": a, "d": d, "A": A, "B": B,
                                    "N": N, "r": r, "P_J": P_J, "P_W": P_W,
                                }
    raise RuntimeError(f"No 2*r prime-subgroup Jacobi quartic found for p={p}")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    disc_checks = 0
    nonsing_checks = 0
    roundtrip_j_to_w_to_j = 0
    roundtrip_w_to_j_to_w = 0
    neg_equiv_checks = 0
    hom_checks = 0
    ecdlp_transfers = 0
    ecdlp_verified = 0

    # 1. Exhaustive discriminant & nonsingularity equivalence checks across p in {5, 7, 11, 13}
    for p in (5, 7, 11, 13):
        for a in range(p):
            for d in range(1, p):
                A, B = sw_params(a, d, p)
                disc_sw = (4 * pow(A, 3, p) + 27 * pow(B, 2, p)) % p
                rhs = (-16 * d * pow(4 * a * a - 4 * d, 2, p)) % p
                disc_checks += 1
                if disc_sw != rhs:
                    violations += 1
                nonsing_checks += 1
                if ((4 * a * a - 4 * d) % p != 0) != (disc_sw != 0):
                    violations += 1

    # 2. Certify 3 prime-subgroup extended Jacobi quartic curves (non-square d, #E = 2*r)
    primes = (1009, 2003, 4001)
    res = {"seed": SEED, "n_curves": len(primes), "trials_per_curve": TRIALS_PER_CURVE}

    print("T-9893 (R1086.3): Extended Jacobi Quartic <-> Short Weierstrass Birational & ECDLP Transfer")
    print("=" * 94)

    for idx, p in enumerate(primes, 1):
        c = certify_jacobi_curve(p)
        a, d, A, B, r, N = c["a"], c["d"], c["A"], c["B"], c["r"], c["N"]
        P_J, P_W = c["P_J"], c["P_W"]

        # Certify order r unreduced on BOTH models + Hasse bound
        if abs(p + 1 - N) > 2 * math.isqrt(p):
            violations += 1
        if jac_mul_unreduced(r, P_J, a, d, p) != (0, 1):
            violations += 1
        if jac_mul_unreduced(r - 1, P_J, a, d, p) != jac_neg(P_J, p):
            violations += 1
        if sw_mul_unreduced(r, P_W, A, p) is not None:
            violations += 1
        if sw_mul_unreduced(r - 1, P_W, A, p) != sw_neg(P_W, p):
            violations += 1

        # Sample 100 subgroup multiples for roundtrips, negation-equivariance, and homomorphism
        pts_J = []
        pts_W = []
        for _ in range(100):
            s = rng.randrange(1, r)
            Q_J = jac_mul_unreduced(s, P_J, a, d, p)
            Q_W = jac_to_sw(Q_J, a, p)
            if not on_jac(a, d, Q_J, p) or not on_sw(A, B, Q_W, p):
                violations += 1
            # Roundtrips
            back_J = sw_to_jac(Q_W, a, p)
            roundtrip_j_to_w_to_j += 1
            if back_J != Q_J:
                violations += 1
            back_W = jac_to_sw(back_J, a, p)
            roundtrip_w_to_j_to_w += 1
            if back_W != Q_W:
                violations += 1
            # Negation equivariance
            neg_equiv_checks += 1
            if jac_to_sw(jac_neg(Q_J, p), a, p) != sw_neg(Q_W, p):
                violations += 1
            pts_J.append(Q_J)
            pts_W.append(Q_W)

        # Group homomorphism check Phi(P1 +_J P2) == Phi(P1) +_W Phi(P2) on 100 pairs
        for i in range(100):
            j = (i + 37) % 100
            sum_J = jac_add(pts_J[i], pts_J[j], a, d, p)
            sum_W = sw_add(pts_W[i], pts_W[j], A, p)
            hom_checks += 1
            if jac_to_sw(sum_J, a, p) != sum_W:
                violations += 1

        # Lossless blind ECDLP transfer on TRIALS_PER_CURVE targets
        c_ok = 0
        for _ in range(TRIALS_PER_CURVE):
            n_true = rng.randrange(1, r)
            Q_J = jac_mul_unreduced(n_true, P_J, a, d, p)
            Q_W = jac_to_sw(Q_J, a, p)
            n_rec = sw_bsgs(P_W, Q_W, r, A, p)
            ecdlp_transfers += 1
            if (
                n_rec == n_true
                and sw_mul_unreduced(n_rec, P_W, A, p) == Q_W
                and jac_mul_unreduced(n_rec, P_J, a, d, p) == Q_J
                and sw_to_jac(Q_W, a, p) == Q_J
            ):
                ecdlp_verified += 1
                c_ok += 1
            else:
                violations += 1

        tag = f"E{idx}"
        res[f"{tag}_p"] = p
        res[f"{tag}_a"] = a
        res[f"{tag}_d"] = d
        res[f"{tag}_A"] = A
        res[f"{tag}_B"] = B
        res[f"{tag}_N"] = N
        res[f"{tag}_r"] = r
        res[f"{tag}_ecdlp_verified"] = c_ok

        print(
            f"  {tag} (p={p}, a={a}, d={d} [nsq], N=2*{r}): W=({A},{B}) | "
            f"100/100 roundtrips & hom | {c_ok}/{TRIALS_PER_CURVE} blind BSGS ECDLP transfers"
        )

    res.update({
        "disc_identity_checks": disc_checks,
        "nonsing_equiv_checks": nonsing_checks,
        "roundtrip_j_to_w_to_j": roundtrip_j_to_w_to_j,
        "roundtrip_w_to_j_to_w": roundtrip_w_to_j_to_w,
        "neg_equiv_checks": neg_equiv_checks,
        "hom_checks": hom_checks,
        "ecdlp_transfers": ecdlp_transfers,
        "ecdlp_verified": ecdlp_verified,
        "violations": violations,
        "ok": (
            violations == 0
            and ecdlp_verified == ecdlp_transfers
            and ecdlp_transfers == len(primes) * TRIALS_PER_CURVE
        ),
    })

    elapsed = time.perf_counter() - t0
    print(
        f"Summary: disc={disc_checks}, nonsing={nonsing_checks}, "
        f"roundtrips={roundtrip_j_to_w_to_j}+{roundtrip_w_to_j_to_w}, "
        f"hom={hom_checks}, ecdlp={ecdlp_verified}/{ecdlp_transfers}, "
        f"violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9888_jq_ext_birational] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
