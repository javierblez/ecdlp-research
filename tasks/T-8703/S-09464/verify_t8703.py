#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8703 (ECDLP.R379.H2):
Huff curve H_{a,b}: a*x*(y^2-1) = b*y*(x^2-1), a=3, b=7, over
p in {1009, 2029}.  Verifies:
  - affine point enumeration and curve membership;
  - unified doubling matches unified P+P on every non-exceptional point;
  - negation collapse P+(-P)=(0,0) on every non-exceptional point;
  - group order N = |E_{a,b}(F_p)| = |H_projective(F_p)| = |H_affine|+3
    and unreduced [N]P=O on all affine points (via extended doubling
    sentinel for exceptional 2-torsion/infinity intermediates).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import sys
import time

PRIMES = (1009, 2029)
A = 3
B = 7
INF = "INF"
IDENT = (0, 0)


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


def sqrt_table(p):
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, y)
    return sq


def roots(val, p, sq):
    val %= p
    if val not in sq:
        return []
    y = sq[val]
    return [y] if y == 0 else [y, p - y]


def enumerate_huff_affine(p, a, b, sq):
    pts = set()
    for x in range(p):
        # a*x*(y^2-1) = b*y*(x^2-1) as quadratic in y
        qa = (a * x) % p
        qb = (-b * (x * x - 1)) % p
        qc = (-a * x) % p
        if qa == 0:
            if qb == 0:
                for y in range(p):
                    pts.add((x, y))
            else:
                pts.add((x, 0))
            continue
        disc = (qb * qb - 4 * qa * qc) % p
        inv2a = pow((2 * qa) % p, -1, p)
        for sr in roots(disc, p, sq):
            y = ((-qb + sr) * inv2a) % p
            if (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0:
                pts.add((x, y))
    return sorted(pts)


def enumerate_weierstrass(p, a, b, sq):
    pts = [None]
    a2 = a * a % p
    b2 = b * b % p
    for u in range(p):
        rhs = (u * (u + a2) % p * (u + b2)) % p
        for v in roots(rhs, p, sq):
            pts.append((u, v))
    return pts


def on_huff(P, p, a, b):
    x, y = P
    return (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0


def huff_add(P, Q, p, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    Dx = (1 + x1 * x2) * (1 - y1 * y2) % p
    Dy = (1 - x1 * x2) * (1 + y1 * y2) % p
    if Dx == 0 or Dy == 0:
        return None
    X = (x1 + x2) * (1 + y1 * y2) % p
    Y = (y1 + y2) * (1 + x1 * x2) % p
    return (X * pow(Dx, -1, p) % p, Y * pow(Dy, -1, p) % p)


def huff_dbl_special(P, p):
    x, y = P
    Dx = (1 + x * x) * (1 - y * y) % p
    Dy = (1 - x * x) * (1 + y * y) % p
    if Dx == 0 or Dy == 0:
        return None
    X = 2 * x * (1 + y * y) % p
    Y = 2 * y * (1 + x * x) % p
    return (X * pow(Dx, -1, p) % p, Y * pow(Dy, -1, p) % p)


def dbl_extended(P, p, a, b):
    if P == INF or P == IDENT:
        return IDENT
    r = huff_add(P, P, p, a, b)
    return INF if r is None else r


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8703",
        "theorem": "ECDLP.R379.H2",
        "a": A,
        "b": B,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    total_points = 0
    total_dbl_match = 0
    total_order_ok = 0

    for p in PRIMES:
        prefix = f"p{p}"
        p_ok = is_prime(p)
        if not p_ok:
            violations += 1
        sq = sqrt_table(p)
        H_pts = enumerate_huff_affine(p, A, B, sq)
        E_pts = enumerate_weierstrass(p, A, B, sq)
        N = len(E_pts)  # E projective = E_affine + infinity
        # Huff projective closure adds three F_p-rational infinity points.
        proj_count_ok = (len(H_pts) + 3 == N)
        if not proj_count_ok:
            violations += 1
        on_curve_ok = sum(1 for P in H_pts if on_huff(P, p, A, B))
        if on_curve_ok != len(H_pts):
            violations += 1
        identity_on = on_huff((0, 0), p, A, B)

        # Doubling matches unified P+P and negation collapse.
        dbl_ok = 0
        dbl_exceptional = 0
        neg_ok = 0
        neg_exceptional = 0
        for P in H_pts:
            pp = huff_add(P, P, p, A, B)
            dd = huff_dbl_special(P, p)
            if pp is None or dd is None:
                if pp is None and dd is None:
                    dbl_exceptional += 1
                else:
                    violations += 1
            elif pp == dd and on_huff(dd, p, A, B):
                dbl_ok += 1
            else:
                violations += 1

            negP = ((-P[0]) % p, (-P[1]) % p)
            nr = huff_add(P, negP, p, A, B)
            if nr is None:
                neg_exceptional += 1
            elif nr == IDENT:
                neg_ok += 1
            else:
                violations += 1

        if dbl_ok + dbl_exceptional != len(H_pts):
            violations += 1
        if neg_ok + neg_exceptional != len(H_pts):
            violations += 1
        if neg_exceptional != dbl_exceptional or neg_ok != dbl_ok:
            violations += 1

        # Unreduced [N]P = O on all affine points.
        order_ok = 0
        order_exceptional_4 = 0
        if N == 1024:
            # 1024 = 2^10: ten extended doublings reach identity (INF->O).
            for P in H_pts:
                R = P
                for _ in range(10):
                    R = dbl_extended(R, p, A, B)
                if R == IDENT:
                    order_ok += 1
                else:
                    violations += 1
        else:
            # General binary double-and-add; exceptional doubling points
            # have order 4 (2P is an infinity 2-torsion sentinel, 4P=O),
            # and N is divisible by 4.
            if N % 4 != 0:
                violations += 1
            for P in H_pts:
                pp = huff_add(P, P, p, A, B)
                if pp is None:
                    R4 = dbl_extended(dbl_extended(P, p, A, B), p, A, B)
                    if R4 == IDENT:
                        order_exceptional_4 += 1
                        order_ok += 1
                    else:
                        violations += 1
                    continue
                R = IDENT
                Q = P
                n = N
                ok = True
                while n > 0:
                    if n & 1:
                        R = huff_add(R, Q, p, A, B)
                        if R is None:
                            ok = False
                            break
                    if n > 1:
                        Qn = huff_add(Q, Q, p, A, B)
                        if Qn is None:
                            ok = False
                            break
                        Q = Qn
                    n >>= 1
                if ok and R == IDENT:
                    order_ok += 1
                else:
                    violations += 1
        if order_ok != len(H_pts):
            violations += 1

        out.update({
            f"{prefix}_prime_ok": p_ok,
            f"{prefix}_affine_points": len(H_pts),
            f"{prefix}_on_curve_ok": on_curve_ok,
            f"{prefix}_projective_points": len(H_pts) + 3,
            f"{prefix}_E_projective_points_N": N,
            f"{prefix}_projective_count_match_ok": proj_count_ok,
            f"{prefix}_identity_on_curve_ok": identity_on,
            f"{prefix}_doubling_match_ok": dbl_ok,
            f"{prefix}_doubling_exceptional_both_undefined": dbl_exceptional,
            f"{prefix}_negation_collapse_ok": neg_ok,
            f"{prefix}_negation_exceptional": neg_exceptional,
            f"{prefix}_order_N_ok": order_ok,
            f"{prefix}_order_exceptional_order4_ok": order_exceptional_4,
        })
        total_points += len(H_pts)
        total_dbl_match += dbl_ok
        total_order_ok += order_ok
        if not (p_ok and proj_count_ok and on_curve_ok == len(H_pts)
                and identity_on and order_ok == len(H_pts)
                and dbl_ok + dbl_exceptional == len(H_pts)
                and neg_ok + neg_exceptional == len(H_pts)):
            violations += 1

    out.update({
        "total_affine_points": total_points,
        "total_doubling_match_ok": total_dbl_match,
        "total_order_N_ok": total_order_ok,
        "violations": violations,
        "ok": (violations == 0 and total_order_ok == total_points
               and total_points > 0),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8703 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
