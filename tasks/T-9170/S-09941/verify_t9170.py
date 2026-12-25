#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9170 (ECDLP.R394.H3):
Okeya-Sakurai y-recovery and quadratic-twist B-independence of the
Montgomery xDBL/xADD ladder.

(a) On Curve25519 (p=2^255-19, A=486662, B=1), for 25 deterministic
    scalars verifies exact (x,y) recovery after the x-only ladder via
    the Okeya-Sakurai identity, plus both recovery identities.
(b) On p=1000003, A=486662, verifies the identical B-independent ladder
    computes [k]P on E_{A,1} and [k]P' on its quadratic twist E_{A,2}
    (smooth twist order), and solves a twist DLP by BSGS.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9170
P255 = (1 << 255) - 19
A255 = 486662
GX = 9
GY = 14781619447589544791020593568409986887264606134616475288964881837755586237401
N_REC = 25

P_TW = 1000003
A_TW = 486662
N_TWIST_INVARIANCE = 10


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_p3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    r = pow(a, (p + 1) // 4, p)
    return r if r * r % p == a else None


def add_weier(Pt, Qt, A, B, p):
    """Addition on B y^2 = x^3 + A x^2 + x."""
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + 1) % p * pow(
            (2 * B * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul_weier(k, Pt, A, B, p):
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = add_weier(R, Q, A, B, p)
        Q = add_weier(Q, Q, A, B, p)
        k >>= 1
    return R


def montgomery_ladder(k, u, p, A):
    """RFC 7748 x-only ladder; B-independent."""
    u %= p
    x2, z2 = 1, 0
    x3, z3 = u, 1
    swap = 0
    a24 = (A - 2) * pow(4, -1, p) % p
    for t in range(254, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3 = x3, x2
            z2, z3 = z3, z2
        swap = kt
        Aa = (x2 + z2) % p
        AA = Aa * Aa % p
        Bb = (x2 - z2) % p
        BB = Bb * Bb % p
        E = (AA - BB) % p
        C = (x3 + z3) % p
        D = (x3 - z3) % p
        DA = D * Aa % p
        CB = C * Bb % p
        x3 = (DA + CB) ** 2 % p
        z3 = u * (DA - CB) ** 2 % p
        x2 = AA * BB % p
        z2 = E * (AA + a24 * E) % p
    if swap:
        x2, x3 = x3, x2
        z2, z3 = z3, z2
    return x2, z2, x3, z3


def ladder_x(k, u, p, A):
    x2, z2, x3, z3 = montgomery_ladder(k, u, p, A)
    if z2 == 0:
        return None
    return x2 * pow(z2, -1, p) % p


def factorize(n):
    fac = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            c = 0
            while m % d == 0:
                m //= d
                c += 1
            fac.append((d, c))
        d += 1 if d == 2 else 2
    if m > 1:
        fac.append((m, 1))
    return fac


def point_order(Pt, N, A, B, p):
    d = N
    for q, _ in factorize(N):
        while d % q == 0 and mul_weier(d // q, Pt, A, B, p) is None:
            d //= q
    return d


def find_point_on_B(p, A, B, min_x=1):
    invB = pow(B, -1, p)
    x = min_x
    while x < p:
        f = (pow(x, 3, p) + A * x * x + x) % p
        if f != 0:
            rhs = f * invB % p
            y = sqrt_p3mod4(rhs, p)
            if y is not None:
                return (x, y)
        x += 1
    raise RuntimeError("no point found")


def bsgs_weier(G, T, r, A, B, p):
    m = math.isqrt(r) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = add_weier(cur, G, A, B, p)
    step = mul_weier(m, G, A, B, p)
    neg_step = None if step is None else (step[0], (-step[1]) % p)
    gamma = T
    for i in range(m + 1):
        if gamma in baby:
            k = (i * m + baby[gamma]) % r
            if mul_weier(k, G, A, B, p) == T:
                return k
        gamma = add_weier(gamma, neg_step, A, B, p)
    return None


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    # (a) Curve25519 Okeya-Sakurai y-recovery for 25 deterministic scalars.
    scalars = []
    while len(scalars) < N_REC:
        k = rng.randrange(1 << 200, 1 << 252)
        if k not in scalars:
            scalars.append(k)
    recoveries = 0
    identity1_ok = 0
    identity2_ok = 0
    for k in scalars:
        Paff = mul_weier(k, (GX, GY), A255, 1, P255)
        if Paff is None:
            violations += 1
            continue
        x2, z2, x3, z3 = montgomery_ladder(k, GX, P255, A255)
        xP = x2 * pow(z2, -1, P255) % P255
        xPlus = x3 * pow(z3, -1, P255) % P255
        if xP != Paff[0]:
            violations += 1
        x1, y1 = GX, GY
        Np = (xP - x1) ** 2 % P255 * xPlus % P255
        L = ((xP * x1 + 1) * (xP + x1 + 2 * A255) - 2 * A255) % P255
        yrec = (L - Np) % P255 * pow(2 * y1 % P255, -1, P255) % P255
        if yrec == Paff[1] and (yrec * yrec - (
                pow(xP, 3, P255) + A255 * xP * xP + xP)) % P255 == 0:
            recoveries += 1
        else:
            violations += 1
        Nm = (1 * (Paff[1] + y1) ** 2 -
              (A255 + xP + x1) * (xP - x1) ** 2) % P255
        if (L - Np - 2 * 1 * Paff[1] * y1) % P255 == 0:
            identity1_ok += 1
        else:
            violations += 1
        if (L - Nm + 2 * 1 * Paff[1] * y1) % P255 == 0:
            identity2_ok += 1
        else:
            violations += 1

    # (b) Twist order, smoothness, B-invariance and twist DLP on p=1000003.
    e_half = (P_TW - 1) // 2
    inv2 = pow(2, -1, P_TW)
    s1 = 0
    s2 = 0
    for x in range(P_TW):
        f = (x * x % P_TW * x + A_TW * x * x + x) % P_TW
        if f != 0:
            l = 1 if pow(f, e_half, P_TW) == 1 else -1
            s1 += l
            s2 += l
    leg_inv2 = 1 if pow(inv2, e_half, P_TW) == 1 else -1
    order_E1 = P_TW + 1 + s1
    twist_order = P_TW + 1 + s2 * leg_inv2
    facs = factorize(twist_order)
    fac_str = "*".join(f"{q}^{e}" if e > 1 else str(q) for q, e in facs)
    smooth_ok = (twist_order > 0 and
                 all(q <= 100000 for q, _ in facs))
    P1 = find_point_on_B(P_TW, A_TW, 1, min_x=3)
    P2 = find_point_on_B(P_TW, A_TW, 2)
    ordP1 = point_order(P1, order_E1, A_TW, 1, P_TW)
    if P1 is None or P2 is None or not (
            (P1[1] * P1[1] * 1 -
             (P1[0] ** 3 + A_TW * P1[0] ** 2 + P1[0])) % P_TW == 0 and
            (2 * P2[1] * P2[1] -
             (P2[0] ** 3 + A_TW * P2[0] ** 2 + P2[0])) % P_TW == 0):
        violations += 1
    twist_scalars = []
    while len(twist_scalars) < N_TWIST_INVARIANCE:
        k = rng.randrange(1 << 64, 1 << 65)
        if k not in twist_scalars:
            twist_scalars.append(k)
    tw_matches1 = 0
    tw_matches2 = 0
    for k in twist_scalars:
        # E_{A,1}
        Q1 = mul_weier(k, P1, A_TW, 1, P_TW)
        x1_lad = ladder_x(k, P1[0], P_TW, A_TW)
        if (Q1 is None and x1_lad is None) or (
                Q1 is not None and x1_lad == Q1[0]):
            tw_matches1 += 1
        else:
            violations += 1
        # E_{A,2}: same x-only ladder function (B-invariant)
        Q2 = mul_weier(k, P2, A_TW, 2, P_TW)
        x2_lad = ladder_x(k, P2[0], P_TW, A_TW)
        if (Q2 is None and x2_lad is None) or (
                Q2 is not None and x2_lad == Q2[0]):
            tw_matches2 += 1
        else:
            violations += 1

    # Twist-attack illustration: BSGS DLP on twist E_{A,2}.
    ordP2 = point_order(P2, twist_order, A_TW, 2, P_TW)
    k_tw = rng.randrange(1, max(2, ordP2))
    Q_tw = mul_weier(k_tw, P2, A_TW, 2, P_TW)
    k_rec = bsgs_weier(P2, Q_tw, ordP2, A_TW, 2, P_TW)
    twist_dlog_ok = (k_rec is not None and k_rec == k_tw % ordP2 and
                     mul_weier(k_rec, P2, A_TW, 2, P_TW) == Q_tw)
    if not twist_dlog_ok:
        violations += 1

    all_ok = (
        violations == 0
        and recoveries == N_REC
        and identity1_ok == N_REC and identity2_ok == N_REC
        and smooth_ok
        and tw_matches1 == N_TWIST_INVARIANCE
        and tw_matches2 == N_TWIST_INVARIANCE
        and twist_dlog_ok
    )
    out = {
        "task_id": "T-9170",
        "seed": SEED,
        "curve25519_scalars_checked": N_REC,
        "okeya_sakurai_recoveries": recoveries,
        "okeya_identity_plus_ok": identity1_ok,
        "okeya_identity_minus_ok": identity2_ok,
        "twist_p": P_TW,
        "twist_A": A_TW,
        "order_E1": order_E1,
        "order_E1_factors": "*".join(
            f"{q}^{e}" if e > 1 else str(q)
            for q, e in factorize(order_E1)),
        "twist_order": twist_order,
        "twist_order_factors": fac_str,
        "twist_smooth_ok": smooth_ok,
        "E1_base_order": ordP1,
        "twist_base1": f"{P1[0]},{P1[1]}",
        "twist_base2": f"{P2[0]},{P2[1]}",
        "twist_scalars_checked": N_TWIST_INVARIANCE,
        "ladder_E1_matches": tw_matches1,
        "ladder_E2_twist_matches": tw_matches2,
        "twist_point_order": ordP2,
        "twist_dlog_recovered_ok": twist_dlog_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9170 in {elapsed:.3f}s; recoveries={recoveries}/25, "
        f"twist_order={twist_order}={fac_str}, E1/E2 ladder="
        f"{tw_matches1}/{tw_matches2} of {N_TWIST_INVARIANCE}, "
        f"twist_dlog={twist_dlog_ok}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
