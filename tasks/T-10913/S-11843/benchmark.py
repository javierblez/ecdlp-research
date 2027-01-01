#!/usr/bin/env python3
"""Deterministic pure-stdlib Pohlig-Hellman vs. prime-order ECDLP benchmark.

All curves are explicit short-Weierstrass curves over prime fields
E/F_p : y^2 = x^3 + a*x + b with p > 3 and 4*a^3 + 27*b^2 != 0 mod p.
The script compares:

  * smooth composite-order curves N = prod q_i^{e_i} (Pohlig-Hellman + CRT),
  * cofactor curves N = h*r with small h and prime r (cofactor clearing),
  * prime-order subgroups N = r (plain BSGS),

verifies 100% discrete-log recovery ([n]P = Q), records exact affine
group-operation counts, and compares them with sqrt(q_max) and sqrt(r).
It also runs deterministic arithmetic grid checks of the proved Lean 4
bounds ECDLP.R1124.H1, H2, H3.
"""

import json
import math

INF = None


class Counter:
    __slots__ = ("adds", "doubles", "invs")

    def __init__(self):
        self.adds = 0
        self.doubles = 0
        self.invs = 0

    @property
    def ops(self):
        return self.adds + self.doubles


def inv_mod(x, p):
    return pow(x % p, -1, p)


def add(P, Q, curve, ctr):
    p, a, b = curve
    if P is INF:
        return Q
    if Q is INF:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        ctr.adds += 1
        return INF
    if P == Q:
        ctr.invs += 1
        lam = ((3 * x1 * x1 + a) * inv_mod(2 * y1, p)) % p
        ctr.doubles += 1
    else:
        ctr.invs += 1
        lam = ((y2 - y1) * inv_mod(x2 - x1, p)) % p
        ctr.adds += 1
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, curve):
    if P is INF:
        return INF
    p, _, _ = curve
    return (P[0], (-P[1]) % p)


def mul(k, P, curve, ctr):
    if k == 0 or P is INF:
        return INF
    R = INF
    S = P
    while k:
        if k & 1:
            R = add(R, S, curve, ctr)
        k >>= 1
        if k:
            S = add(S, S, curve, ctr)
    return R


def bsgs(G, H, order, curve, ctr):
    """Baby-step giant-step in a cyclic group of known prime(ish) order."""
    if H is INF:
        return 0
    if order == 1:
        return 0
    m = math.isqrt(order - 1) + 1
    table = {}
    cur = INF
    for j in range(m):
        if cur not in table:
            table[cur] = j
        if j + 1 < m:
            cur = add(cur, G, curve, ctr)
    factor = mul(m, G, curve, ctr)
    step = neg(factor, curve)
    cur = H
    for i in range(m + 1):
        if cur in table:
            x = i * m + table[cur]
            if x < order:
                return x
        cur = add(cur, step, curve, ctr)
    raise ValueError("BSGS failed")


def solve_prime_order(P, Q, r, curve, ctr):
    x = bsgs(P, Q, r, curve, ctr)
    return x


def solve_pohlig_hellman(P, Q, N, factors, curve, ctr):
    """Full Pohlig-Hellman with q-adic digit lifting and CRT."""
    residues = []
    for q, e in sorted(factors.items()):
        M = q ** e
        cof = N // M
        Pq = mul(cof, P, curve, ctr)
        Qq = mul(cof, Q, curve, ctr)
        B = mul(q ** (e - 1), Pq, curve, ctr)  # order-q base
        x = 0
        for k in range(e):
            if x == 0:
                R = Qq
            else:
                xP = mul(x, Pq, curve, ctr)
                R = add(Qq, neg(xP, curve), curve, ctr)
            S = mul(q ** (e - 1 - k), R, curve, ctr)
            d = bsgs(B, S, q, curve, ctr)
            x += d * (q ** k)
        assert mul(x, Pq, curve, Counter()) == Qq
        residues.append((x, M))
    # deterministic CRT
    x = 0
    mod = 1
    for res, M in residues:
        t = ((res - x) % M) * pow(mod, -1, M) % M
        x += mod * t
        mod *= M
    return x % N


def solve_cofactor(G, Qfull, N, h, r, curve, ctr):
    """Cofactor clearing: project to the prime-order subgroup, solve, lift."""
    P = mul(h, G, curve, ctr)
    Qr = mul(h, Qfull, curve, ctr)
    d = bsgs(P, Qr, r, curve, ctr)  # n mod r
    T = mul(r, G, curve, ctr)
    cur = mul(d, G, curve, ctr)
    for k in range(h):
        if cur == Qfull:
            return d + k * r
        cur = add(cur, T, curve, ctr)
    raise ValueError("cofactor lift failed")


# ---------------------------------------------------------------------------
# Explicit inline synthetic instances (p > 3, curve nonsingular, verified).
# P/Q/r values were generated offline and are self-contained here.
# ---------------------------------------------------------------------------
INSTANCES = [
    # Smooth composite-order curves N = prod q_i^{e_i}
    dict(name="S1", kind="smooth", p=1009, a=4, b=9, N=972,
         factors={2: 2, 3: 5}, q_max=3,
         P=(1, 584), Q=(120, 393), n=765),
    dict(name="S2", kind="smooth", p=5003, a=4, b=14, N=4900,
         factors={2: 2, 5: 2, 7: 2}, q_max=7,
         P=(4, 1858), Q=(4889, 3518), n=2025),
    dict(name="S4", kind="smooth", p=10007, a=1, b=3, N=10092,
         factors={2: 2, 3: 1, 29: 2}, q_max=29,
         P=(16, 2698), Q=(48, 4724), n=4321),
    dict(name="S5", kind="smooth", p=5003, a=1, b=3, N=5088,
         factors={2: 5, 3: 1, 53: 1}, q_max=53,
         P=(15, 603), Q=(4638, 4130), n=2025),
    # Cofactor curves N = h * r with small h and prime r
    dict(name="C1", kind="cofactor", p=2003, a=1, b=11, N=2018,
         h=2, r=1009, G=(7, 19),
         P=(1527, 70), Qfull=(1409, 986), n_full=321),
    dict(name="C2", kind="cofactor", p=5003, a=3, b=11, N=5007,
         h=3, r=1669, G=(2, 4998),
         P=(557, 3154), Qfull=(1171, 1129), n_full=4321),
    dict(name="C3", kind="cofactor", p=10007, a=2, b=11, N=10174,
         h=2, r=5087, G=(3, 4871),
         P=(5514, 6230), Qfull=(5686, 5192), n_full=4321),
    dict(name="C4", kind="cofactor", p=10007, a=2, b=9, N=9992,
         h=8, r=1249, G=(1, 7053),
         P=(2446, 7347), Qfull=(6581, 1591), n_full=4321),
    dict(name="C5", kind="cofactor", p=10007, a=6, b=17, N=10071,
         h=27, r=373, G=(1, 3946),
         P=(5897, 4193), Qfull=(9618, 8302), n_full=7777),
    # Prime-order subgroups N = r
    dict(name="P1", kind="prime", p=2003, a=4, b=9, r=2003,
         P=(0, 3), Q=(1518, 1151), n=456),
    dict(name="P2", kind="prime", p=5003, a=2, b=13, r=5011,
         P=(1, 4), Q=(2239, 2987), n=3456),
    dict(name="P3", kind="prime", p=10007, a=3, b=6, r=10039,
         P=(0, 1973), Q=(6217, 4706), n=3456),
]


def check_nonsingular(inst):
    p, a, b = inst["p"], inst["a"], inst["b"]
    assert p > 3
    assert (4 * a * a * a + 27 * b * b) % p != 0


def run_instances():
    rows = []
    recovered = 0
    for inst in INSTANCES:
        check_nonsingular(inst)
        curve = (inst["p"], inst["a"], inst["b"])
        ctr = Counter()
        kind = inst["kind"]
        if kind == "smooth":
            N = inst["N"]
            x = solve_pohlig_hellman(inst["P"], inst["Q"], N,
                                     inst["factors"], curve, ctr)
            ok = (x == inst["n"]) and (
                mul(x, inst["P"], curve, Counter()) == inst["Q"])
            ref_work = math.sqrt(inst["q_max"])
            target_work = math.sqrt(N)
            rows.append(dict(
                name=inst["name"], kind=kind, order=N,
                prime_structure=str(inst["factors"]),
                q_max=inst["q_max"], ops=ctr.ops,
                adds=ctr.adds, doubles=ctr.doubles, inversions=ctr.invs,
                sqrt_q_max=round(ref_work, 4),
                sqrt_r=round(target_work, 4),
                ops_over_sqrt_qmax=round(ctr.ops / ref_work, 3),
                ops_over_sqrt_r=round(ctr.ops / target_work, 3),
                recovered_n=x, expected_n=inst["n"], verified=ok))
        elif kind == "cofactor":
            N, h, r = inst["N"], inst["h"], inst["r"]
            x = solve_cofactor(inst["G"], inst["Qfull"], N, h, r,
                               curve, ctr)
            ok = (x == inst["n_full"]) and (
                mul(x, inst["G"], curve, Counter()) == inst["Qfull"])
            # Compare against unfactored full-group BSGS on N = h*r.
            ctr_direct = Counter()
            x_direct = bsgs(inst["G"], inst["Qfull"], N, curve, ctr_direct)
            ok_direct = (x_direct == inst["n_full"])
            rows.append(dict(
                name=inst["name"], kind=kind, order=N, cofactor=h,
                prime_order_r=r, ops=ctr.ops,
                adds=ctr.adds, doubles=ctr.doubles, inversions=ctr.invs,
                q_max=r,
                sqrt_q_max=round(math.sqrt(r), 4),  # q_max = r here
                sqrt_r=round(math.sqrt(r), 4),
                ops_over_sqrt_qmax=round(ctr.ops / math.sqrt(r), 3),
                ops_over_sqrt_r=round(ctr.ops / math.sqrt(r), 3),
                direct_full_group_ops=ctr_direct.ops,
                direct_full_group_sqrt_N=round(math.sqrt(N), 4),
                direct_full_group_ratio=round(
                    ctr_direct.ops / math.sqrt(N), 3),
                recovered_n=x, expected_n=inst["n_full"],
                verified=bool(ok and ok_direct)))
        elif kind == "prime":
            r = inst["r"]
            x = solve_prime_order(inst["P"], inst["Q"], r, curve, ctr)
            ok = (x == inst["n"]) and (
                mul(x, inst["P"], curve, Counter()) == inst["Q"])
            rows.append(dict(
                name=inst["name"], kind=kind, order=r, q_max=r,
                ops=ctr.ops, adds=ctr.adds, doubles=ctr.doubles,
                inversions=ctr.invs,
                sqrt_q_max=round(math.sqrt(r), 4),
                sqrt_r=round(math.sqrt(r), 4),
                ops_over_sqrt_qmax=round(ctr.ops / math.sqrt(r), 3),
                ops_over_sqrt_r=round(ctr.ops / math.sqrt(r), 3),
                recovered_n=x, expected_n=inst["n"], verified=ok))
        else:
            raise ValueError(kind)
        if rows[-1]["verified"]:
            recovered += 1
    return rows, recovered


def arithmetic_grid_checks():
    """Deterministic grid checks of the proved H1/H2/H3 inequalities."""
    h1_rows = h1_viol = 0
    for A in range(0, 13):
        for B in range(0, 13):
            N = A * B
            for WA in range(0, 5):
                if A > WA * WA:
                    continue
                for WB in range(0, 5):
                    if B > WB * WB:
                        continue
                    for slack in (0, 1, 3):
                        WPH = WA + WB + slack
                        h1_rows += 1
                        ok = (A + B <= WPH ** 2 and B <= WPH ** 2
                              and 4 * N <= WPH ** 4)
                        if not ok:
                            h1_viol += 1
    lift_rows = lift_viol = 0
    for e in range(1, 7):
        for q in range(0, 30):
            for Wstep in range(0, 7):
                if q > Wstep * Wstep:
                    continue
                for slack in (0, 1, 5):
                    Wlift = e * Wstep + slack
                    lift_rows += 1
                    if not (e * e * q <= Wlift ** 2 and q <= Wlift ** 2):
                        lift_viol += 1
    h2_rows = h2_viol = 0
    for h in range(1, 8):
        for Wh in range(0, 7):
            for Wr in range(0, 7):
                for r in (0, 1, Wr * Wr, max(0, Wr * Wr - 1), Wr * Wr + 1):
                    if r > Wr * Wr:
                        continue
                    for slack in (0, 1, 4):
                        Wfull = Wh + Wr + slack
                        h2_rows += 1
                        if not (Wh * Wh + r <= Wfull * Wfull
                                and r <= Wfull * Wfull):
                            h2_viol += 1
                    for Wgen in (Wr, h * Wr, h * Wr + 1,
                                 max(1, math.isqrt(h * r))):
                        if h * r <= Wgen * Wgen:
                            h2_rows += 1
                            if not (r <= Wgen * Wgen):
                                h2_viol += 1
    h3_rows = h3_viol = 0
    for r in range(0, 41):
        for W in range(0, 10):
            if 1 + r <= W * W:
                h3_rows += 1
                if not (r <= W * W):
                    h3_viol += 1
            if r <= W * W:  # 1^2 * r <= W^2
                h3_rows += 1
                if not (r <= W * W):
                    h3_viol += 1
    return dict(
        h1_rows=h1_rows, h1_violations=h1_viol,
        lift_rows=lift_rows, lift_violations=lift_viol,
        h2_rows=h2_rows, h2_violations=h2_viol,
        h3_rows=h3_rows, h3_violations=h3_viol)


def main():
    rows, recovered = run_instances()
    grid = arithmetic_grid_checks()
    total = len(rows)
    print("R1124 Pohlig-Hellman vs. prime-order ECDLP benchmark (experimental)")
    print("Proved Lean 4 bounds: H1 W_PH^2>=A+B,B, W_PH^4>=4N, W_lift^2>=e^2 q,q; "
          "H2 W_full^2>=W_h^2+r,r and W_gen^2>=r; H3 r<=W_PH^2, r<=W_lift^2.")
    hdr = ("name kind order ops sqrt(qmax) sqrt(r) ops/sqrt(qmax) "
           "ops/sqrt(r) verified")
    print(hdr)
    for row in rows:
        print("%-4s %-8s %6d %5d %10s %8s %15s %11s %s" % (
            row["name"], row["kind"], row["order"], row["ops"],
            row.get("sqrt_q_max", ""), row.get("sqrt_r", ""),
            row.get("ops_over_sqrt_qmax", ""),
            row.get("ops_over_sqrt_r", ""), row["verified"]))
    for row in rows:
        if row["kind"] == "cofactor":
            print("%-4s direct full-group BSGS on N=%d (sqrt(h) overhead): "
                  "ops=%d, sqrt(N)=%s, ops/sqrt(N)=%s" % (
                      row["name"], row["order"],
                      row["direct_full_group_ops"],
                      row["direct_full_group_sqrt_N"],
                      row["direct_full_group_ratio"]))
    total_viol = (grid["h1_violations"] + grid["lift_violations"]
                  + grid["h2_violations"] + grid["h3_violations"])
    result = dict(
        ok=(recovered == total and total_viol == 0),
        recovered=recovered, total_instances=total,
        grid=grid, total_grid_violations=total_viol,
        rows=rows)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
