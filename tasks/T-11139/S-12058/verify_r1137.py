#!/usr/bin/env python3
"""
Deterministic AGM linear-representation benchmark for T-11139 / R1137 Step 3.

The script builds three synthetic prime-order elliptic curves over prime fields
with group order r in [10^3, 10^5].  For each curve it instruments

  * BSGS, and
  * Pollard rho (Floyd cycle detection)

as explicit algebraic straight-line programs (SLPs) in the Algebraic Group
Model (AGM).  Every generated point is stored with a linear representation
Z = [alpha]P + [beta]Q, with (alpha, beta) in (Z/rZ)^2.  At every generated
point the representation is re-derived independently as alpha*P + beta*Q and
compared with the maintained group point.  At each collision the discrete log
is recovered from

    (beta_1 - beta_2) * n == (alpha_2 - alpha_1)  (mod r),

and the recovered value is checked against the embedded secret n.

Cost model (matching ECDLP.R1137.H2 at c = 2): C_grp = 1, C_rep = 2,
T = number of SLP group additions, m = number of represented points generated
(including the start), and W_alg = T*C_grp + m*C_rep.  Fixed step vectors used
by the SLP are precomputed outside T.

The final stdout line is a compact JSON object beginning with
ECDLP_RESULT_JSON: so the platform reproduce check can parse it.
"""

import json
import math
import sys

# p, a, b, r, P=(x,y), n.  The n values were drawn with
# random.Random(1137 + i).randrange(2, r - 1) for i = 0, 1, 2.
CURVES = [
    (1009, 1, 14, 1013, (0, 584), 410),
    (10007, 1, 28, 9851, (2, 5425), 4732),
    (99991, 1, 94, 99559, (0, 1732), 14927),
]

C_GRP = 1
C_REP = 2


def is_prime(n: int) -> bool:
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


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def add(P, Q, p, a):
    """Affine addition on y^2 = x^3 + a*x + b over F_p."""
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
    return (x3, y3)


def mul(k, P, p, a):
    """Double-and-add scalar multiplication (not counted in SLP T)."""
    R = None
    while k > 0:
        if k & 1:
            R = add(R, P, p, a)
        P = add(P, P, p, a)
        k >>= 1
    return R


def count_points(p, a, b):
    """Exact #E(F_p) by Legendre-sum evaluation."""
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            s += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            s += 1
        else:
            s -= 1
    return p + 1 + s


def rep_point(rep, actual, P, Q, p, a, r):
    """Check that the representation reproduces the maintained group point."""
    alpha, beta = rep[0] % r, rep[1] % r
    recomputed = add(mul(alpha, P, p, a), mul(beta, Q, p, a), p, a)
    return recomputed == actual


def verify_curve(p, a, b, r, P, n):
    """Check the curve, its prime order, the generator, and Q = n*P."""
    assert p > 3 and is_prime(p)
    assert (4 * a ** 3 + 27 * b * b) % p != 0
    assert is_prime(r)
    assert 1000 <= r <= 100000
    assert P is not None
    x, y = P
    assert (x * x * x + a * x + b - y * y) % p == 0
    assert mul(r, P, p, a) is None, "P does not have order r"
    assert count_points(p, a, b) == r, "point count does not equal r"
    Q = mul(n, P, p, a)
    assert Q is not None and mul(r, Q, p, a) is None
    return Q


def bsgs(P, Q, n, r, p, a):
    """BSGS as an AGM SLP with full baby/giant tables.

    Baby steps: jP for j = 0..m-1, representation (j mod r, 0).
    Giant steps: Q - i*m*P for i = 0..m-1, representation
    (-i*m mod r, 1).  A collision gives n = j + i*m mod r.
    """
    m = math.isqrt(r)
    if m * m < r:
        m += 1

    T = 0
    m_out = 0
    reps_checked = 0
    violations = 0

    # Baby table jP, representation (j, 0).
    baby = {}
    Pt = None
    for j in range(m):
        if j > 0:
            Pt = add(Pt, P, p, a)
            T += 1
        rep = (j % r, 0)
        if not rep_point(rep, Pt, P, Q, p, a, r):
            violations += 1
        reps_checked += 1
        baby[Pt] = (j % r, rep)
        m_out += 1

    # Giant table Q - i*m*P, representation (-i*m, 1).
    mP = mul(m, P, p, a)
    neg_mP = neg(mP, p)
    giant = []
    Z = Q
    repZ = (0 % r, 1 % r)
    if not rep_point(repZ, Z, P, Q, p, a, r):
        violations += 1
    reps_checked += 1
    giant.append((Z, repZ))
    m_out += 1
    for i in range(1, m):
        Z = add(Z, neg_mP, p, a)
        T += 1
        repZ = ((repZ[0] - m) % r, repZ[1])
        if not rep_point(repZ, Z, P, Q, p, a, r):
            violations += 1
        reps_checked += 1
        giant.append((Z, repZ))
        m_out += 1

    # Find the first collision and recover n.
    collision = None
    for i, (Z, repZ) in enumerate(giant):
        if Z in baby:
            jb, repb = baby[Z]
            collision = (i, jb, repb, repZ)
            break
    assert collision is not None, "BSGS did not find a collision"
    i, jb, repb, repZ = collision
    lhs = (repb[1] - repZ[1]) % r
    rhs = (repZ[0] - repb[0]) % r
    formula_ok = ((lhs * n - rhs) % r == 0)
    if not formula_ok:
        violations += 1
    n_rec = None if lhs == 0 else rhs * pow(lhs, -1, r) % r
    if n_rec != n:
        violations += 1
        n_rec = None

    W_alg = T * C_GRP + m_out * C_REP
    return {
        "T": T,
        "m": m_out,
        "W_alg": W_alg,
        "collision_i": i,
        "collision_j": jb,
        "formula_ok": formula_ok,
        "recovered": n_rec,
        "reps_checked": reps_checked,
        "violations": violations,
    }


def rho(P, Q, n, r, p, a):
    """Pollard rho with Floyd cycle detection as an AGM SLP.

    The walk state is a represented point.  The next step is chosen by the
    x-coordinate mod 3 and is one of P, Q, or 2Q; the representation is
    updated componentwise.  Every state is re-derived from its representation.
    """
    PQ = add(P, Q, p, a)
    twoQ = mul(2, Q, p, a)
    # Step vectors P, Q, 2Q.  All have beta >= 0, so a cycle's beta-sum is
    # a positive integer < r and the collision pair has beta_1 != beta_2.
    step_pts = (P, Q, twoQ)

    def do_step(S, rep):
        if S is None:
            rem = rep[0] % 3
        else:
            rem = S[0] % 3
        if rem == 0:
            d, da, db = step_pts[0], 1, 0
        elif rem == 1:
            d, da, db = step_pts[1], 0, 1
        else:
            d, da, db = step_pts[2], 0, 2
        newS = add(S, d, p, a)
        newRep = ((rep[0] + da) % r, (rep[1] + db) % r)
        if not rep_point(newRep, newS, P, Q, p, a, r):
            raise AssertionError("rho representation mismatch")
        return newS, newRep

    S = PQ
    rep = (1 % r, 1 % r)
    if not rep_point(rep, S, P, Q, p, a, r):
        raise AssertionError("rho start representation mismatch")

    tortoise = (S, rep)
    hare = (S, rep)
    T = 0
    m_out = 1
    reps_checked = 1
    max_iter = 20 * math.isqrt(r) + 1000
    while T < max_iter:
        tortoise = do_step(*tortoise)
        T += 1
        m_out += 1
        reps_checked += 1
        hare = do_step(*hare)
        T += 1
        m_out += 1
        reps_checked += 1
        hare = do_step(*hare)
        T += 1
        m_out += 1
        reps_checked += 1
        if tortoise[0] == hare[0]:
            break
    else:
        raise AssertionError("rho did not collide within the iteration bound")

    (St, rept) = tortoise
    (Sh, reph) = hare
    lhs = (rept[1] - reph[1]) % r
    rhs = (reph[0] - rept[0]) % r
    formula_ok = ((lhs * n - rhs) % r == 0)
    violations = 0 if formula_ok else 1
    if lhs == 0:
        # The two representations coincide in beta; this deterministic walk
        # should not produce it, but report it rather than divide by zero.
        n_rec = None
        violations += 1
    else:
        n_rec = rhs * pow(lhs, -1, r) % r
        if n_rec != n:
            violations += 1
            n_rec = None

    W_alg = T * C_GRP + m_out * C_REP
    return {
        "T": T,
        "m": m_out,
        "W_alg": W_alg,
        "formula_ok": formula_ok,
        "recovered": n_rec,
        "reps_checked": reps_checked,
        "violations": violations,
    }


def main():
    rows = []
    total = {
        "curves": 0,
        "bsgs_recovered": 0,
        "rho_recovered": 0,
        "representation_checks": 0,
        "violations": 0,
        "total_T_bsgs": 0,
        "total_m_bsgs": 0,
        "total_W_bsgs": 0,
        "total_T_rho": 0,
        "total_m_rho": 0,
        "total_W_rho": 0,
    }

    print("T-11139 / R1137 Step 3: AGM linear-representation benchmark")
    print("C_grp=%d C_rep=%d  (W_alg = T*C_grp + m*C_rep)" % (C_GRP, C_REP))
    print()
    header = "%-4s %-8s %-7s %-6s %-8s %-8s %-10s %-12s %-12s %-8s %-8s %-8s %-8s" % (
        "i", "p", "r", "n", "alg", "T", "m", "W_alg",
        "T/sqrt(r)", "W_alg/sqrt(r)", "formula", "recovered", "viol",
    )
    print(header)
    print("-" * len(header))

    for i, (p, a, b, r, P, n) in enumerate(CURVES):
        Q = verify_curve(p, a, b, r, P, n)
        total["curves"] += 1

        for alg, fn in (("BSGS", bsgs), ("rho", rho)):
            res = fn(P, Q, n, r, p, a)
            total["representation_checks"] += res["reps_checked"]
            total["violations"] += res["violations"]
            if res["recovered"] == n:
                if alg == "BSGS":
                    total["bsgs_recovered"] += 1
                else:
                    total["rho_recovered"] += 1
            total["total_T_%s" % alg.lower()] += res["T"]
            total["total_m_%s" % alg.lower()] += res["m"]
            total["total_W_%s" % alg.lower()] += res["W_alg"]

            sqrt_r = math.sqrt(r)
            print(
                "%-4d %-8d %-7d %-6d %-8s %-8d %-8d %-10d %-12.4f %-12.4f %-8s %-8s %-8d"
                % (
                    i, p, r, n, alg, res["T"], res["m"], res["W_alg"],
                    res["T"] / sqrt_r, res["W_alg"] / sqrt_r,
                    "ok" if res["formula_ok"] else "FAIL",
                    str(res["recovered"]),
                    res["violations"],
                )
            )

    # Sanity: every curve/algebra pair recovered n and had zero violations.
    ok = (
        total["curves"] == len(CURVES)
        and total["bsgs_recovered"] == len(CURVES)
        and total["rho_recovered"] == len(CURVES)
        and total["violations"] == 0
    )
    final = {
        "ok": bool(ok),
        "curves": total["curves"],
        "bsgs_recovered": total["bsgs_recovered"],
        "rho_recovered": total["rho_recovered"],
        "representation_checks": total["representation_checks"],
        "violations": total["violations"],
        "total_T_bsgs": total["total_T_bsgs"],
        "total_m_bsgs": total["total_m_bsgs"],
        "total_W_bsgs": total["total_W_bsgs"],
        "total_T_rho": total["total_T_rho"],
        "total_m_rho": total["total_m_rho"],
        "total_W_rho": total["total_W_rho"],
    }
    print()
    print("ECDLP_RESULT_JSON: " + json.dumps(final, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
