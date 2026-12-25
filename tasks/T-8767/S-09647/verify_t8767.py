#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8767 (ECDLP.R1038.H1):
Tate normal form E_{b,c}: y^2+(1-c)xy-by=x^3-bx^2 universal multiples
+-P, +-2P, +-3P and X_1(4)/X_1(5)/X_1(6) torsion loci.

Verifies 9 pre-verified cofactor-N prime-subgroup curves:
  X_1(4) (N=4): (p,b,c,r) = (1009,11,0,241), (2029,22,0,509),
                             (4099,36,0,997)
  X_1(5) (N=5): (1009,21,21,191), (2029,11,11,397), (4099,3,3,809)
  X_1(6) (N=6): (1009,702,26,163), (2029,110,10,337), (4099,1722,41,683)
For each curve:
  - certifies p prime, nonzero discriminant, torsion-locus relation
    (c=0 / c=b / b=c+c^2), and exact group order N*r by full Legendre
    point counting over F_p;
  - computes P=(0,0), -P, [2]P, [-2]P, [3]P, [-3]P using unreduced
    general Weierstrass addition and checks exact coordinates
    (0,0),(0,b),(b,bc),(b,0),(c,b-c),(c,c^2);
  - verifies exact order N of P=(0,0) via unreduced [N]P=O and
    [N-1]P=-P;
  - finds a nonzero point G of exact prime order r (cleared cofactor N)
    and verifies unreduced [r]G=O, [r-1]G=-G.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import sys
import time

CURVES = (
    # (p, b, c, r, N, locus)
    (1009, 11, 0, 241, 4, "X1(4)"),
    (2029, 22, 0, 509, 4, "X1(4)"),
    (4099, 36, 0, 997, 4, "X1(4)"),
    (1009, 21, 21, 191, 5, "X1(5)"),
    (2029, 11, 11, 397, 5, "X1(5)"),
    (4099, 3, 3, 809, 5, "X1(5)"),
    (1009, 702, 26, 163, 6, "X1(6)"),
    (2029, 110, 10, 337, 6, "X1(6)"),
    (4099, 1722, 41, 683, 6, "X1(6)"),
)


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


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def point_count(p, b, c):
    """Exact #E_{b,c}(F_p) by Legendre sum of quadratic in y."""
    exp = (p - 1) // 2
    a1 = (1 - c) % p
    a2 = (-b) % p
    a3 = (-b) % p
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + a2 * x * x) % p
        Bc = (a1 * x + a3) % p
        disc = (Bc * Bc + 4 * rhs) % p
        if disc == 0:
            cnt += 1
        elif pow(disc, exp, p) == 1:
            cnt += 2
    return cnt


def on_curve(P, p, b, c):
    if P is None:
        return True
    x, y = P
    lhs = (y * y + (1 - c) * x * y - b * y) % p
    rhs = (x * x % p * x - b * x * x) % p
    return lhs == rhs


def neg(P, p, b, c):
    if P is None:
        return None
    x, y = P
    return (x, (-y - (1 - c) * x + b) % p)


def ec_add(P, Q, p, b, c):
    """General Weierstrass addition on E_{b,c}."""
    if P is None:
        return Q
    if Q is None:
        return P
    a1 = (1 - c) % p
    a2 = (-b) % p
    a3 = (-b) % p
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2 + a1 * x1 + a3) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * a2 * x1 - a1 * y1)
               * pow((2 * y1 + a1 * x1 + a3) % p, -1, p) % p)
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    nu = (y1 - lam * x1) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam + a1) * x3 - nu - a3) % p
    return (x3, y3)


def ec_mul(k, P, p, b, c):
    """Unreduced binary double-and-add."""
    if k < 0:
        P = neg(P, p, b, c)
        k = -k
    res = None
    cur = P
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, p, b, c)
        cur = ec_add(cur, cur, p, b, c)
        n >>= 1
    return res


def find_point(p, b, c):
    a1 = (1 - c) % p
    a2 = (-b) % p
    a3 = (-b) % p
    inv2 = (p + 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + a2 * x * x) % p
        Bc = (a1 * x + a3) % p
        disc = (Bc * Bc + 4 * rhs) % p
        y = tonelli(disc, p)
        if y is None:
            continue
        y1 = ((-Bc + y) * inv2) % p
        P = (x, y1)
        if on_curve(P, p, b, c):
            return P
    return None


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8767",
        "theorem": "ECDLP.R1038.H1",
        "curves_total": len(CURVES),
        "curves_ok": 0,
        "group_orders_ok": 0,
        "point_coordinates_ok": 0,
        "P_order_N_ok": 0,
        "prime_subgroup_generator_ok": 0,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| locus | p | b | c | N | r | #E | coords | P ord N | [r]G=O |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|---|---|---|", file=sys.stderr)

    for idx, (p, b, c, r, N, locus) in enumerate(CURVES):
        p_ok = is_prime(p)
        r_ok = is_prime(r)
        # General Weierstrass discriminant for a1=1-c,a2=-b,a3=-b,a4=0,a6=0:
        a1 = (1 - c) % p
        a2 = (-b) % p
        a3 = (-b) % p
        b2 = (a1 * a1 + 4 * a2) % p
        b4 = (2 * 0 + a1 * a3) % p
        b6 = (a3 * a3) % p
        b8 = (a2 * a3 * a3) % p
        disc_val = (
            -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6
            + 9 * b2 * b4 * b6
        ) % p
        nonsing = disc_val != 0
        locus_ok = (
            (locus == "X1(4)" and c % p == 0)
            or (locus == "X1(5)" and c % p == b % p)
            or (locus == "X1(6)" and b % p == (c + c * c) % p)
        )
        Ncnt = point_count(p, b, c)
        order_ok = (Ncnt == N * r)
        if order_ok:
            out["group_orders_ok"] += 1
        else:
            violations += 1

        P = (0, 0)
        P_on = on_curve(P, p, b, c)
        Pneg = neg(P, p, b, c)
        twoP = ec_add(P, P, p, b, c)
        negTwoP = neg(twoP, p, b, c)
        threeP = ec_add(twoP, P, p, b, c)
        negThreeP = neg(threeP, p, b, c)
        expected = {
            "P": (0, 0),
            "negP": (0, b % p),
            "2P": (b % p, b * c % p),
            "neg2P": (b % p, 0),
            "3P": (c % p, (b - c) % p),
            "neg3P": (c % p, c * c % p),
        }
        coords_ok = all([
            P_on,
            Pneg == expected["negP"],
            twoP == expected["2P"],
            negTwoP == expected["neg2P"],
            threeP == expected["3P"],
            negThreeP == expected["neg3P"],
            on_curve(twoP, p, b, c),
            on_curve(threeP, p, b, c),
        ])
        if coords_ok:
            out["point_coordinates_ok"] += 1
        else:
            violations += 1

        NP = ec_mul(N, P, p, b, c)
        Nm1P = ec_mul(N - 1, P, p, b, c)
        nonzero_multiples = all(
            ec_mul(k, P, p, b, c) is not None for k in range(1, N)
        )
        P_order_ok = (
            P is not None and N > 1 and NP is None
            and Nm1P == Pneg and nonzero_multiples
        )
        if P_order_ok:
            out["P_order_N_ok"] += 1
        else:
            violations += 1

        # Find a point of exact prime order r in the cofactor-N subgroup.
        G = None
        Q = find_point(p, b, c)
        # Search deterministic points until cofactor clearing yields order r.
        for x in range(p):
            rhs = (x * x % p * x + a2 * x * x) % p
            Bc = (a1 * x + a3) % p
            dd = (Bc * Bc + 4 * rhs) % p
            y = tonelli(dd, p)
            if y is None:
                continue
            y1 = ((-Bc + y) * (p + 1) // 2) % p
            cand = (x, y1)
            if not on_curve(cand, p, b, c):
                continue
            Gc = ec_mul(N, cand, p, b, c)
            if Gc is not None and ec_mul(r, Gc, p, b, c) is None:
                G = Gc
                break
        if G is not None:
            rG = ec_mul(r, G, p, b, c)
            rm1G = ec_mul(r - 1, G, p, b, c)
            sub_ok = (
                rG is None and rm1G == neg(G, p, b, c)
                and on_curve(G, p, b, c)
            )
        else:
            sub_ok = False
        if sub_ok:
            out["prime_subgroup_generator_ok"] += 1
        else:
            violations += 1

        row_ok = all([p_ok, r_ok, nonsing, locus_ok, order_ok,
                      coords_ok, P_order_ok, sub_ok])
        if row_ok:
            out["curves_ok"] += 1
        else:
            violations += 1
        out.update({
            f"c{idx}_locus": locus,
            f"c{idx}_p": p,
            f"c{idx}_b": b,
            f"c{idx}_c": c,
            f"c{idx}_N": N,
            f"c{idx}_r": r,
            f"c{idx}_p_prime_ok": p_ok,
            f"c{idx}_r_prime_ok": r_ok,
            f"c{idx}_nonsingular_ok": nonsing,
            f"c{idx}_locus_relation_ok": locus_ok,
            f"c{idx}_group_order_Nr": Ncnt,
            f"c{idx}_group_order_Nr_ok": order_ok,
            f"c{idx}_four_six_points_ok": coords_ok,
            f"c{idx}_P_order_N_ok": P_order_ok,
            f"c{idx}_prime_subgroup_rG_O_ok": sub_ok,
        })
        print(
            f"| {locus} | {p} | {b} | {c} | {N} | {r} | {Ncnt} | "
            f"{coords_ok} | {P_order_ok} | {sub_ok} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and out["curves_ok"] == len(CURVES)
        and out["group_orders_ok"] == len(CURVES)
        and out["point_coordinates_ok"] == len(CURVES)
        and out["P_order_N_ok"] == len(CURVES)
        and out["prime_subgroup_generator_ok"] == len(CURVES)
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8767 verification in {elapsed:.3f}s; "
        f"curves={out['curves_ok']}/{len(CURVES)}; violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
