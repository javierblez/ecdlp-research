#!/usr/bin/env python3
"""T-10832 / ECDLP.R1120.H3: deterministic Velu isogeny transfer benchmark.

Pure Python 3 standard library, deterministic, runs in a few seconds.

For each prime p in {1009, 2003, 4001} and each ell in {2, 3}, the script
selects a short-Weierstrass curve E / F_p : y^2 = x^3 + a*x + b with a = 1
and the smallest b >= 0 such that #E(F_p) = ell * r with r prime and r != ell.

It builds an explicit Velu ell-isogeny phi: E -> E' with kernel G = <T>:
    phi(Q) = Q + sum_{S in G, S != O} ((Q + S) - S)
    E' : y^2 = x^3 + a' x + b'
    a' = a - 5 t,  b' = b - 7 w  (mod p),
where t = sum t_S and w = sum (4 y_S^2 + x_S t_S), summed over one
representative of each pair {S, -S} in G, and
    t_S = 3 x_S^2 + a           if 2S = O,
    t_S = 2 (3 x_S^2 + a)       otherwise.

Verified for every instance:
  * E and E' are nonsingular over F_p;
  * phi maps every F_p-point of E into E'(F_p), kernel phi = G exactly;
  * the image has size #E / ell (including O);
  * Tate invariance: #E(F_p) = #E'(F_p), checked by independent counts;
  * phi is a homomorphism on deterministic point samples;
  * for P of order r, phi(P) has order r, and phi([k]P) = [k]phi(P)
    for EVERY k in {0,...,r-1} (exhaustive discrete-log preservation on
    the prime-order subgroup <P>);
  * BSGS recovers log_P(Q) and log_{phi(P)}(phi(Q)) exactly for a fixed
    list of scalars, and the transfer route is charged its Velu evaluation
    cost 2*(ell-1) group additions (two evaluations) in addition to BSGS.

The script also exhaustively checks the arithmetic implication H3 on a
small grid and prints a single final line prefixed with ECDLP_RESULT_JSON:.
"""

import json
import math
import random
import time

START = time.time()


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


def count_points(p, a, b):
    n = 1  # point at infinity
    e = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, e, p) == 1:
            n += 2
    return n


def all_points(p, a, b):
    squares = {}
    for y in range(p):
        squares.setdefault(y * y % p, []).append(y)
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in squares.get(rhs, []):
            pts.append((x, y))
    return pts


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def mul(P, k, p, a):
    R = None
    B = P
    while k:
        if k & 1:
            R = add(R, B, p, a)
        B = add(B, B, p, a)
        k >>= 1
    return R


def bsgs(P, Q, r, p, a):
    """Return (k, group_additions, m) with Q = [k]P and 0 <= k < r."""
    m = math.isqrt(r - 1) + 1  # ceil(sqrt(r))
    table = {}
    cur = None
    adds = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = add(cur, P, p, a)
        adds += 1
    factor = neg(mul(P, m, p, a), p)
    cur = Q
    for i in range(m + 1):
        if cur in table:
            k = (i * m + table[cur]) % r
            if mul(P, k, p, a) == Q:
                return k, adds, m
        cur = add(cur, factor, p, a)
        adds += 1
    raise AssertionError("BSGS failed")


def select_curve(p, ell):
    a = 1
    for b in range(0, 500):
        if (4 * a ** 3 + 27 * b * b) % p == 0:
            continue
        N = count_points(p, a, b)
        if N % ell == 0:
            r = N // ell
            if r != ell and is_prime(r):
                return a, b, N, r
    raise AssertionError(("no curve", p, ell))


def run_instance(p, ell):
    assert is_prime(p)
    a, b, N, r = select_curve(p, ell)
    pts = all_points(p, a, b)
    assert len(pts) == N

    # Deterministically extract a kernel generator T of order ell and a
    # subgroup generator P of order r from the lexicographic point list.
    T = None
    P = None
    for cand in pts[1:]:
        if T is None:
            t = mul(cand, r, p, a)
            if t is not None:
                T = t
        if P is None:
            pp = mul(cand, ell, p, a)
            if pp is not None:
                P = pp
        if T is not None and P is not None:
            break
    assert T is not None and P is not None
    assert mul(T, ell, p, a) is None
    assert mul(P, r, p, a) is None
    G = [mul(T, i, p, a) for i in range(ell)]
    assert len(set(G)) == ell

    # Velu codomain coefficients (one representative from each {S, -S}).
    reps = []
    seen = set()
    for S in G[1:]:
        if S in seen:
            continue
        reps.append(S)
        seen.add(S)
        seen.add(neg(S, p))
    t_sum = 0
    w_sum = 0
    for S in reps:
        xS, yS = S
        g = (3 * xS * xS + a) % p
        t_s = g if add(S, S, p, a) is None else (2 * g) % p
        t_sum = (t_sum + t_s) % p
        w_sum = (w_sum + 4 * yS * yS + xS * t_s) % p
    a2 = (a - 5 * t_sum) % p
    b2 = (b - 7 * w_sum) % p
    assert (4 * a2 ** 3 + 27 * b2 * b2) % p != 0

    def phi(Q):
        if Q is None:
            return None
        x0, y0 = Q
        x = x0
        y = y0
        for S in G[1:]:
            QS = add(Q, S, p, a)
            if QS is None:
                return None
            x = (x + QS[0] - S[0]) % p
            y = (y + QS[1] - S[1]) % p
        return (x, y)

    # Exhaustive pointwise check: image lies on E', kernel is exactly G.
    images = []
    kernel_hits = 0
    for Q in pts:
        im = phi(Q)
        if im is None:
            kernel_hits += 1
            assert Q in G
        else:
            x, y = im
            assert (y * y - x ** 3 - a2 * x - b2) % p == 0
            images.append(im)
    assert kernel_hits == ell
    assert len(set(images)) + 1 == N // ell

    # Tate invariance via an independent point count on E'.
    N2 = count_points(p, a2, b2)
    assert N2 == N

    # Homomorphism on a deterministic sample of pairs.
    hom_checks = 0
    sample = pts[:: max(1, len(pts) // 60)][:60]
    for Q in sample:
        for R in sample[::7]:
            assert phi(add(Q, R, p, a)) == add(phi(Q), phi(R), p, a2)
            hom_checks += 1

    phiP = phi(P)
    assert phiP is not None
    assert mul(phiP, r, p, a2) is None

    # Exhaustive discrete-log preservation on <P>: phi([k]P) = [k]phi(P)
    # for every k in Z/rZ (r up to ~2027, cheap incremental multiplication).
    curP = None
    curPhi = None
    full_dlog_checks = 0
    for k in range(r):
        assert phi(curP) == curPhi
        curP = add(curP, P, p, a)
        curPhi = add(curPhi, phiP, p, a2)
        full_dlog_checks += 1
    assert curP is None and curPhi is None

    # BSGS recovery on a fixed set of nonzero scalars, plus work accounting.
    rng = random.Random(100003 * p + ell)
    ks = [1, 2, 3, 5, 17, 42, 100, r - 1]
    ks += sorted(rng.sample(range(1, r), 8))
    rows = []
    for k in ks:
        Q = mul(P, k, p, a)
        k_direct, adds_direct, m = bsgs(P, Q, r, p, a)
        phiQ = phi(Q)
        assert phiQ == mul(phiP, k, p, a2)
        k_transfer, adds_transfer_bsgs, m2 = bsgs(phiP, phiQ, r, p, a2)
        assert m == m2
        assert k_direct == k % r and k_transfer == k % r
        velu_adds = 2 * (ell - 1)
        rows.append({
            "k": k,
            "log_direct": k_direct,
            "log_transfer": k_transfer,
            "bsgs_m": m,
            "direct_additions": adds_direct,
            "transfer_bsgs_additions": adds_transfer_bsgs,
            "velu_evaluation_additions": velu_adds,
            "transfer_total_additions": adds_transfer_bsgs + velu_adds,
        })

    return {
        "p": p,
        "ell": ell,
        "a": a,
        "b": b,
        "N_E": N,
        "r": r,
        "kernel_generator_T": list(T),
        "P": list(P),
        "a_prime": a2,
        "b_prime": b2,
        "N_E_prime": N2,
        "tate_invariant": N2 == N,
        "points_checked_exhaustively": len(pts),
        "kernel_size": kernel_hits,
        "image_size_incl_O": len(set(images)) + 1,
        "homomorphism_checks": hom_checks,
        "full_subgroup_dlog_checks": full_dlog_checks,
        "phi_P": list(phiP),
        "dlog_rows": rows,
        "max_direct_additions": max(x["direct_additions"] for x in rows),
        "max_transfer_total_additions":
            max(x["transfer_total_additions"] for x in rows),
    }


def check_h3_grid():
    """Exhaustively verify the H3 arithmetic implication on a small grid."""
    checked = 0
    violations = 0
    for c in range(1, 4):
        for M in range(1, 4):
            C = c * M
            for Wf in range(0, 5):
                for Wt in range(0, 5):
                    Wtot = Wf + Wt
                    for r0 in range(0, 41):
                        branch1 = r0 <= Wt * Wt
                        for Niso in range(0, C * Wf + 1):
                            branch2 = (Niso <= C * Wf and
                                       C * C * r0 <= Niso * Niso)
                            if branch1 or branch2:
                                checked += 1
                                if r0 > Wtot * Wtot:
                                    violations += 1
    return checked, violations


def main():
    instances = [run_instance(p, ell)
                 for p in (1009, 2003, 4001) for ell in (2, 3)]
    total_dlog = sum(len(x["dlog_rows"]) for x in instances)
    total_full = sum(x["full_subgroup_dlog_checks"] for x in instances)
    h3_checked, h3_violations = check_h3_grid()
    all_ok = (
        len(instances) == 6
        and all(x["tate_invariant"] for x in instances)
        and h3_violations == 0
        and all(
            row["log_direct"] == row["log_transfer"] == row["k"] % x["r"]
            for x in instances for row in x["dlog_rows"]
        )
        and all(
            row["transfer_total_additions"] >= row["direct_additions"]
            for x in instances for row in x["dlog_rows"]
        )
    )
    result = {
        "ok": all_ok,
        "task": "T-10832",
        "theorem": "ECDLP.R1120.H3",
        "instances": instances,
        "instance_count": len(instances),
        "all_tate_invariant": all(x["tate_invariant"] for x in instances),
        "bsgs_dlog_preservation_checks": total_dlog,
        "full_subgroup_dlog_checks": total_full,
        "h3_grid_cases_checked": h3_checked,
        "h3_grid_violations": h3_violations,
        "runtime_s": round(time.time() - START, 3),
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    compact = {
        "ok": all_ok,
        "task": "T-10832",
        "theorem": "ECDLP.R1120.H3",
        "instance_count": len(instances),
        "all_tate_invariant": result["all_tate_invariant"],
        "bsgs_dlog_preservation_checks": total_dlog,
        "full_subgroup_dlog_checks": total_full,
        "h3_grid_cases_checked": h3_checked,
        "h3_grid_violations": h3_violations,
        "runtime_s": result["runtime_s"],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(compact, sort_keys=True))
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
