#!/usr/bin/env python3
"""T-10832 / R1120 Step 3 (H3): Velu isogeny transfer benchmark.

Deterministic pure-stdlib Python. For each p in {1009, 2003, 4001} and
ell in {2, 3} a curve E/F_p: y^2 = x^3 + x + b is selected by a fixed
deterministic search (a = 1, smallest b >= 0 with #E(F_p) = ell * r,
r prime, r != ell), so E has a rational ell-isogeny and a prime-order
subgroup of order r coprime to ell.

The Velu isogeny phi: E -> E' with kernel G = <T>, ord(T) = ell, is
    phi(Q) = Q + sum_{S in G \\ {O}} ((Q + S) - S)   (coordinatewise),
with codomain E': y^2 = x^3 + a' x + b', a' = a - 5 t, b' = b - 7 w,
where, summing over representatives S of (G \\ {O}) / {+-1},
    t = sum t_S,  w = sum (4 y_S^2 + x_S t_S),
    t_S = 3 x_S^2 + a  if 2S = O, else 2 (3 x_S^2 + a).

Verified exhaustively on every F_p-point of every instance:
  * phi(Q) lies on E' for all Q; phi(Q) = O iff Q in G;
  * #E(F_p) = #E'(F_p) (Tate invariance), both counted exactly;
  * |image phi| = #E / ell (including O);
  * phi is a homomorphism on deterministic sample pairs;
  * ord(phi(P)) = r for P of order r (kernel meets <P> trivially).
For k in a fixed test set, Q = [k]P: BSGS recovers
log_P(Q) on E and log_{phi(P)}(phi(Q)) on E' and the two agree
(exact discrete-log preservation). Work is counted in group additions
(baby steps + giant steps, same m = ceil(sqrt(r)) on both curves);
the transfer route additionally pays two Velu evaluations, each
costing ell - 1 point additions in the sum formula. Hence the
transfer total is never below the direct total: no work is saved,
matching the H3 collapse r <= W_tot^2.
"""
import json
import math
import time

START = time.time()


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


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


def count_points(p, a, b):
    n = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n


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
    while k:
        if k & 1:
            R = add(R, P, p, a)
        P = add(P, P, p, a)
        k >>= 1
    return R


def bsgs(P, Q, r, p, a):
    """Return (k, additions) with Q = [k]P, 0 <= k < r. Counts every
    group addition performed (baby-step and giant-step chains)."""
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


def run_instance(p, ell):
    a = 1
    b = None
    N = r = None
    for cand_b in range(0, 500):
        if (4 * a ** 3 + 27 * cand_b * cand_b) % p == 0:
            continue
        n = count_points(p, a, cand_b)
        if n % ell == 0 and is_prime(n // ell) and n // ell != ell:
            b, N, r = cand_b, n, n // ell
            break
    assert b is not None, (p, ell)

    pts = all_points(p, a, b)
    assert len(pts) == N

    # Kernel generator T of order ell and P of order r, found
    # deterministically from the lexicographic point list.
    T = P = None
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
    assert mul(T, ell, p, a) is None and T != None
    assert mul(P, r, p, a) is None and P is not None
    G = [mul(T, i, p, a) for i in range(ell)]
    assert len(set(G)) == ell

    # Velu codomain coefficients (representatives mod +-1).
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
        g = (3 * S[0] * S[0] + a) % p
        t_s = g if add(S, S, p, a) is None else (2 * g) % p
        t_sum = (t_sum + t_s) % p
        w_sum = (w_sum + 4 * S[1] * S[1] + S[0] * t_s) % p
    a2 = (a - 5 * t_sum) % p
    b2 = (b - 7 * w_sum) % p
    assert (4 * a2 ** 3 + 27 * b2 * b2) % p != 0

    def phi(Q):
        if Q is None:
            return None
        x, y = Q
        for S in G[1:]:
            QS = add(Q, S, p, a)
            if QS is None:
                return None
            x = (x + QS[0] - S[0]) % p
            y = (y + QS[1] - S[1]) % p
        return (x, y)

    # Exhaustive checks over all F_p-points.
    images = []
    kernel_hits = 0
    for Q in pts:
        im = phi(Q)
        if im is None:
            kernel_hits += 1
            assert Q in G, (p, ell, Q)
        else:
            assert (im[1] * im[1] - im[0] ** 3 - a2 * im[0] - b2) % p == 0
            images.append(im)
    assert kernel_hits == ell
    assert len(set(images)) + 1 == N // ell  # +1 for O

    N2 = count_points(p, a2, b2)
    assert N2 == N, (p, ell, N, N2)  # Tate invariance

    # Homomorphism on deterministic pairs (stride sample).
    hom_checks = 0
    sample = pts[:: max(1, len(pts) // 60)][:60]
    for Q in sample:
        for R in sample[::7]:
            assert phi(add(Q, R, p, a)) == add(phi(Q), phi(R), p, a2)
            hom_checks += 1

    phiP = phi(P)
    assert phiP is not None and mul(phiP, r, p, a2) is None

    # Discrete-log preservation + work comparison.
    ks = [1, 2, 3, 5, 17, 42, 100, r - 1]
    rows = []
    for k in ks:
        Q = mul(P, k, p, a)
        k_direct, adds_direct, m = bsgs(P, Q, r, p, a)
        phiQ = phi(Q)
        assert phiQ == mul(phiP, k, p, a2)
        k_transfer, adds_transfer_bsgs, m2 = bsgs(phiP, phiQ, r, p, a2)
        assert m == m2
        assert k_direct == k % r and k_transfer == k % r
        velu_adds = 2 * (ell - 1)  # two evaluations, ell-1 additions each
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
        "p": p, "ell": ell, "a": a, "b": b, "N_E": N, "r": r,
        "kernel_generator_T": list(T), "P": list(P),
        "a_prime": a2, "b_prime": b2, "N_E_prime": N2,
        "tate_invariant": N2 == N,
        "points_checked_exhaustively": len(pts),
        "kernel_size": kernel_hits,
        "image_size_incl_O": len(set(images)) + 1,
        "homomorphism_checks": hom_checks,
        "phi_P": list(phiP),
        "dlog_rows": rows,
        "max_direct_additions": max(x["direct_additions"] for x in rows),
        "max_transfer_total_additions":
            max(x["transfer_total_additions"] for x in rows),
    }


def main():
    instances = [run_instance(p, ell)
                 for p in (1009, 2003, 4001) for ell in (2, 3)]
    total_dlog = sum(len(x["dlog_rows"]) for x in instances)
    result = {
        "ok": True,
        "instances": instances,
        "instance_count": len(instances),
        "dlog_preservation_checks": total_dlog,
        "all_tate_invariant": all(x["tate_invariant"] for x in instances),
        "runtime_s": round(time.time() - START, 3),
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print("ECDLP_RESULT_JSON " + json.dumps({"ok": True}))


if __name__ == "__main__":
    main()
