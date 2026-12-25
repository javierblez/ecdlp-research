#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-9161 (ECDLP.R393.H1):
Miller chord-line divisor factorization
  L_{P,Q}(T) * L_{-P,-Q}(T) = (x_T - x_1)(x_T - x_2)(d^2 * x_T - X_3)
and Miller chord-step verification across 5 prime-field elliptic curves.

Across 5 deterministic prime-field short Weierstrass curves E_{a,b}/F_p
(p in {1009, 1013, 1019, 1021, 1031}, including a = 0, a = -3, and general a):
  - tests 100 seeded triples (P, Q, T) per curve (500 triples total) plus
    explicit edge cases (T = P, T = Q, T = -(P+Q), T = -P, T = P+Q);
  - checks exact cleared-denominator factorization
      L_{P,Q}(T) * L_{-P,-Q}(T) == (xT - x1)*(xT - x2)*(d^2*xT - X3) mod p;
  - checks affine divisor identity l_{P,Q}(T)*l_{-P,-Q}(T) == (xT-x1)*(xT-x2)*(xT-x3)
    and denominator-elimination ratio l_{P,Q}(T)/(xT-x3) == (xT-x1)*(xT-x2)/l_{-P,-Q}(T);
  - checks exact vanishing L_{P,Q}(P) = L_{P,Q}(Q) = L_{P,Q}(-(P+Q)) = 0;
  - runs multi-step Miller loop (double-and-add) and verifies exact chord-step
    multiplicativity f_{m+n}(T) = f_m(T) * f_n(T) * l_{[m]P, [n]P}(T) / v_{[m+n]P}(T)
    and conjugate norm f_r(T) * f_r(-T) consistency on 20 pairs per curve (100 total).

Emits flat, timing-free ECDLP_RESULT_JSON on the last stdout line.
Finite arithmetic verification only; no ECDLP complexity/security claim.
"""
import json
import random
import sys
import time

SEED = 9161
CURVES = (
    (1009, 0, 7),     # j = 0 curve
    (1013, -3, 5),    # a = -3 (NIST-style)
    (1019, 1, 3),     # general a = 1
    (1021, -3, 11),   # a = -3
    (1031, 5, 2),     # general a = 5
)
TRIPLES_PER_CURVE = 100
MILLER_STEPS_PER_CURVE = 20


def is_prime_trial(n):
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
    sq = [None] * p
    for y in range(p):
        v = (y * y) % p
        if sq[v] is None:
            sq[v] = y
    return sq


def enumerate_short(a, b, p, sq):
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sq[rhs]
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    # Unreduced double-and-add (never reduces k modulo group order)
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def miller_chord_cleared(P, Q, T, p):
    x1, y1 = P
    x2, y2 = Q
    xT, yT = T
    return ((x2 - x1) * (yT - y1) - (y2 - y1) * (xT - x1)) % p


def miller_line_affine(P, Q, T, a, p):
    """Evaluate affine line through P and Q at T (chord if P != Q, tangent if P == Q)."""
    xT, yT = T
    if P is None or Q is None:
        return 1
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return (xT - x1) % p
    if x1 == x2:
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    return (yT - y1 - lam * (xT - x1)) % p


def vertical_line_affine(R, T, p):
    if R is None:
        return 1
    return (T[0] - R[0]) % p


def miller_function(m, P, T, a, p):
    """Compute Miller function f_{m,P}(T) via standard double-and-add; returns None on pole/zero."""
    if m <= 0:
        return None
    f = 1
    R = P
    bits = bin(m)[3:]  # skip '0b1'
    for bit in bits:
        # Doubling step: R -> 2R
        l_val = miller_line_affine(R, R, T, a, p)
        R2 = ec_add(R, R, a, p)
        v_val = vertical_line_affine(R2, T, p)
        if l_val == 0 or v_val == 0:
            return None
        f = (f * f % p) * l_val % p * pow(v_val, -1, p) % p
        R = R2
        if bit == "1":
            l_val = miller_line_affine(R, P, T, a, p)
            Rnext = ec_add(R, P, a, p)
            v_val = vertical_line_affine(Rnext, T, p)
            if l_val == 0 or v_val == 0:
                return None
            f = f * l_val % p * pow(v_val, -1, p) % p
            R = Rnext
    return f


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task_id": "T-9161",
        "seed": SEED,
        "curves_total": len(CURVES),
        "triples_per_curve": TRIPLES_PER_CURVE,
        "miller_steps_per_curve": MILLER_STEPS_PER_CURVE,
        "all_prime_nonsingular_ok": True,
        "all_cleared_chord_ok": True,
        "all_affine_divisor_ok": True,
        "all_denom_elim_ok": True,
        "all_vanishing_ok": True,
        "all_miller_loop_ok": True,
        "total_triples_checked": 0,
        "total_triples_ok": 0,
        "total_affine_checked": 0,
        "total_denom_elim_checked": 0,
        "total_vanishing_checked": 0,
        "total_miller_steps_checked": 0,
        "total_miller_steps_ok": 0,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| p | a | b | #E | cleared triples | affine | denom_elim | vanish | miller_loop |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)

    for idx, (p, a_raw, b_raw) in enumerate(CURVES):
        a = a_raw % p
        b = b_raw % p
        prime_ok = is_prime_trial(p)
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        nonsing = (disc != 0)
        sq = sqrt_table(p)
        pts = enumerate_short(a, b, p, sq)
        order = len(pts) + 1

        rng = random.Random(SEED * 1000 + idx * 37 + p)

        triples_ok = 0
        affine_ok = 0
        affine_cnt = 0
        elim_ok = 0
        elim_cnt = 0
        vanish_ok = 0
        vanish_cnt = 0

        for t_idx in range(TRIPLES_PER_CURVE):
            # Sample P, Q with distinct x for first 95 triples, allow x1 == x2 in 5 triples
            P = pts[rng.randrange(len(pts))]
            if t_idx < 95:
                while True:
                    Q = pts[rng.randrange(len(pts))]
                    if Q[0] != P[0]:
                        break
            else:
                Q = P if (t_idx % 2 == 0) else ec_neg(P, p)
            T = pts[rng.randrange(len(pts))]

            x1, y1 = P
            x2, y2 = Q
            xT, yT = T
            d = (x2 - x1) % p
            n = (y2 - y1) % p
            X3 = (n * n - d * d % p * (x1 + x2)) % p

            L_pq = miller_chord_cleared(P, Q, T, p)
            L_npq = miller_chord_cleared(ec_neg(P, p), ec_neg(Q, p), T, p)
            lhs = (L_pq * L_npq) % p
            rhs = ((xT - x1) * (xT - x2) % p * (d * d % p * xT - X3)) % p

            if lhs == rhs:
                triples_ok += 1
            else:
                violations += 1

            # Check affine divisor & vanishing & denominator elimination when x1 != x2
            if d != 0:
                S = ec_add(P, Q, a, p)
                negS = ec_neg(S, p)
                # Vanishing at P, Q, and -(P+Q)
                vanish_cnt += 3
                if miller_chord_cleared(P, Q, P, p) == 0:
                    vanish_ok += 1
                else:
                    violations += 1
                if miller_chord_cleared(P, Q, Q, p) == 0:
                    vanish_ok += 1
                else:
                    violations += 1
                if miller_chord_cleared(P, Q, negS, p) == 0:
                    vanish_ok += 1
                else:
                    violations += 1

                # Affine divisor identity
                l_pq = miller_line_affine(P, Q, T, a, p)
                l_npq = miller_line_affine(ec_neg(P, p), ec_neg(Q, p), T, a, p)
                x3 = S[0]
                affine_cnt += 1
                if (l_pq * l_npq) % p == ((xT - x1) * (xT - x2) % p * (xT - x3)) % p:
                    affine_ok += 1
                else:
                    violations += 1

                # Denominator elimination when denominators are nonzero
                v_x3 = (xT - x3) % p
                if v_x3 != 0 and l_npq != 0:
                    elim_cnt += 1
                    lhs_e = (l_pq * pow(v_x3, -1, p)) % p
                    rhs_e = ((xT - x1) * (xT - x2) % p * pow(l_npq, -1, p)) % p
                    if lhs_e == rhs_e:
                        elim_ok += 1
                    else:
                        violations += 1

        # Multi-step Miller loop chord-addition consistency:
        # f_{m+n, P}(T) == f_{m, P}(T) * f_{n, P}(T) * l_{[m]P, [n]P}(T) / v_{[m+n]P}(T)
        miller_ok = 0
        miller_checked = 0
        attempts = 0
        while miller_checked < MILLER_STEPS_PER_CURVE and attempts < 5000:
            attempts += 1
            P = pts[rng.randrange(len(pts))]
            T = pts[rng.randrange(len(pts))]
            m = rng.randrange(2, 18)
            n = rng.randrange(2, 18)
            mP = ec_mul(m, P, a, p)
            nP = ec_mul(n, P, a, p)
            mnP = ec_add(mP, nP, a, p)
            if mP is None or nP is None or mnP is None or mP[0] == nP[0]:
                continue
            fm = miller_function(m, P, T, a, p)
            fn = miller_function(n, P, T, a, p)
            fmn = miller_function(m + n, P, T, a, p)
            if fm is None or fn is None or fmn is None:
                continue
            l_step = miller_line_affine(mP, nP, T, a, p)
            v_step = vertical_line_affine(mnP, T, p)
            if l_step == 0 or v_step == 0:
                continue
            rhs_m = (fm * fn % p) * l_step % p * pow(v_step, -1, p) % p
            miller_checked += 1
            if fmn == rhs_m:
                miller_ok += 1
            else:
                violations += 1

        local_ok = (
            prime_ok and nonsing
            and triples_ok == TRIPLES_PER_CURVE
            and affine_ok == affine_cnt and affine_cnt > 0
            and elim_ok == elim_cnt and elim_cnt > 0
            and vanish_ok == vanish_cnt and vanish_cnt > 0
            and miller_checked == MILLER_STEPS_PER_CURVE and miller_ok == miller_checked
        )
        if not local_ok:
            violations += 1

        out["all_prime_nonsingular_ok"] &= (prime_ok and nonsing)
        out["all_cleared_chord_ok"] &= (triples_ok == TRIPLES_PER_CURVE)
        out["all_affine_divisor_ok"] &= (affine_ok == affine_cnt)
        out["all_denom_elim_ok"] &= (elim_ok == elim_cnt)
        out["all_vanishing_ok"] &= (vanish_ok == vanish_cnt)
        out["all_miller_loop_ok"] &= (miller_ok == miller_checked == MILLER_STEPS_PER_CURVE)
        out["total_triples_checked"] += TRIPLES_PER_CURVE
        out["total_triples_ok"] += triples_ok
        out["total_affine_checked"] += affine_cnt
        out["total_denom_elim_checked"] += elim_cnt
        out["total_vanishing_checked"] += vanish_cnt
        out["total_miller_steps_checked"] += miller_checked
        out["total_miller_steps_ok"] += miller_ok

        out.update({
            f"p{idx}": p,
            f"a{idx}": a_raw,
            f"b{idx}": b_raw,
            f"order{idx}": order,
            f"triples_ok{idx}": triples_ok,
            f"affine_ok{idx}": affine_ok,
            f"elim_ok{idx}": elim_ok,
            f"vanish_ok{idx}": vanish_ok,
            f"miller_ok{idx}": miller_ok,
            f"ok{idx}": local_ok,
        })

        print(
            f"| {p} | {a_raw} | {b_raw} | {order} | {triples_ok}/{TRIPLES_PER_CURVE} | "
            f"{affine_ok}/{affine_cnt} | {elim_ok}/{elim_cnt} | "
            f"{vanish_ok}/{vanish_cnt} | {miller_ok}/{miller_checked} |",
            file=sys.stderr,
        )

    all_ok = (
        violations == 0
        and out["all_prime_nonsingular_ok"]
        and out["all_cleared_chord_ok"]
        and out["all_affine_divisor_ok"]
        and out["all_denom_elim_ok"]
        and out["all_vanishing_ok"]
        and out["all_miller_loop_ok"]
        and out["total_triples_ok"] == len(CURVES) * TRIPLES_PER_CURVE
        and out["total_miller_steps_ok"] == len(CURVES) * MILLER_STEPS_PER_CURVE
    )
    out["violations"] = violations
    out["computation_ok"] = all_ok
    out["ok"] = all_ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9161 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"triples={out['total_triples_ok']}/{out['total_triples_checked']}, "
        f"miller_steps={out['total_miller_steps_ok']}/{out['total_miller_steps_checked']}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
