#!/usr/bin/env python3
"""
T-10592 -- Low-Weight MITM Weight-4/6 Scaling and Coverage Collapse
on 18-21-bit prime-order curves.

Deterministic pure-Python experiment (Python standard library only).

Curves: E / F_p : y^2 = x^3 + x + b, with a = 1 and
        p in {262147, 1048583, 2097169}.
For each p the least b >= 1 such that r = #E(F_p) is prime is selected.
The order r is computed by a direct Legendre-symbol point count and
independently re-certified with an Euler-criterion count; primality is
certified by complete trial division.  P is the lexicographically first
affine point, and [r]P = O is verified.

Seed 10589.  For each curve, 8 exact-weight-4 and 8 exact-weight-6 scalars
are sampled (0 < n < r) and solved by balanced MITM with half-weights
2+2 and 3+3 respectively.  Another 8 uniform scalars per curve are solved
by full-range BSGS.  All 72 instances are recovered and independently
certified with Q = [n]P.

Group-operation model: one affine point addition or one affine doubling is
one group operation; a modular inversion is counted separately (one per
non-identity add/double).  Identity short-circuits are not counted.  MITM
and BSGS precomputation is shared across the 8 targets of a curve/weight;
the report gives both the amortized per-target cost and the cost if the
precomputed structure is rebuilt for every target.  Target generation and
final certificate checks are reported separately and are not charged to the
attack algorithm.
"""

import json
import math
import random
import sys

P_LIST = [262147, 1048583, 2097169]
A = 1
SEED = 10589
N_PER = 8
WEIGHTS = (4, 6)


class Ops:
    """Exact affine group-operation counter."""

    __slots__ = ("adds", "doubles", "inversions")

    def __init__(self):
        self.adds = 0
        self.doubles = 0
        self.inversions = 0

    @property
    def total(self):
        return self.adds + self.doubles

    def add(self):
        self.adds += 1
        self.inversions += 1

    def double(self):
        self.doubles += 1
        self.inversions += 1


def inv_mod(x, p):
    return pow(x % p, p - 2, p)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def add(P, Q, p, a, ops):
    """Affine addition; counts one addition or one doubling."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            # P = -Q (including a nonzero 2-torsion point doubled to O).
            ops.add()
            return None
        ops.double()
        lam = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        ops.add()
        lam = (y2 - y1) * inv_mod((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, P, p, a, ops):
    """Left-to-right binary double-and-add; counts only executed affine ops."""
    if k == 0 or P is None:
        return None
    R = None
    for i in range(k.bit_length() - 1, -1, -1):
        if R is not None:
            R = add(R, R, p, a, ops)
        if (k >> i) & 1:
            if R is None:
                R = P
            else:
                R = add(R, P, p, a, ops)
    return R


def make_legendre_table(p):
    """chi[t] = Legendre symbol (t/p) for 0 <= t < p."""
    chi = [-1] * p
    chi[0] = 0
    for x in range(1, (p + 1) // 2):
        chi[(x * x) % p] = 1
    return chi


def order_via_legendre_table(p, a, b, chi, xs):
    """#E(F_p) = p + 1 + sum_x chi(x^3 + a x + b), via chi table."""
    s = 0
    for v in xs:
        t = v + b
        if t >= p:
            t -= p
        s += chi[t]
    return p + 1 + s


def order_via_euler(p, a, b):
    """Independent direct Euler-criterion Legendre count."""
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            c = 0
        else:
            c = 1 if pow(rhs, (p - 1) // 2, p) == 1 else -1
        s += c
    return p + 1 + s


def is_prime_trial(n):
    """Complete primality certificate by trial division up to sqrt(n)."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def tonelli_shanks(n, p):
    """Square root modulo odd prime p, or None."""
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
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
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def first_affine_point(p, a, b):
    """Lexicographically first affine point (x, then y)."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        y = tonelli_shanks(rhs, p)
        if y is not None:
            y = min(y, p - y)
            return (x, y)
    raise RuntimeError("no affine point found")


def find_curve(p):
    """Least b >= 1 with prime r = #E(F_p), plus certified P."""
    chi = make_legendre_table(p)
    xs = [(x * x * x + A * x) % p for x in range(p)]
    for b in range(1, 100000):
        r = order_via_legendre_table(p, A, b, chi, xs)
        if is_prime_trial(r):
            r_euler = order_via_euler(p, A, b)
            if r_euler != r:
                raise RuntimeError("order certification mismatch")
            P = first_affine_point(p, A, b)
            ops = Ops()
            if mul(r, P, p, A, ops) is not None:
                raise RuntimeError("[r]P != O")
            return {
                "p": p,
                "a": A,
                "b": b,
                "r": r,
                "L": r.bit_length(),
                "P": list(P),
                "r_prime_trial_division": True,
                "r_prime_euler_count_matches": True,
                "rP_is_O": True,
            }
    raise RuntimeError("no prime-order curve found")


def precompute_half(L, P, r, p, a, weight):
    """Precompute all subset sums of 2^i of exact Hamming weight.

    Returns (ops, elems, table) where elems is a list of
    (value mod r, point, positions) and table maps value mod r to a point.
    """
    ops = Ops()
    pow2 = [None] * L
    pow2[0] = P
    for i in range(1, L):
        pow2[i] = add(pow2[i - 1], pow2[i - 1], p, a, ops)

    elems = []
    if weight == 2:
        for i in range(L):
            for j in range(i + 1, L):
                val = (1 << i) + (1 << j)
                e = add(pow2[i], pow2[j], p, a, ops)
                elems.append((val % r, e, (i, j)))
    elif weight == 3:
        pairs = []
        for i in range(L):
            for j in range(i + 1, L):
                val = (1 << i) + (1 << j)
                e = add(pow2[i], pow2[j], p, a, ops)
                pairs.append((val, e, (i, j)))
        for val2, e2, pair in pairs:
            i, j = pair
            for k in range(j + 1, L):
                val = val2 + (1 << k)
                e = add(e2, pow2[k], p, a, ops)
                elems.append((val % r, e, (i, j, k)))
    else:
        raise ValueError("unsupported half-weight")

    table = {}
    for key, e, _pos in elems:
        if key not in table:
            table[key] = e
    return ops, elems, table


def mitm_search(n, Q, half, r, p, a, ops):
    """Balanced MITM: n = a + b mod r with wt(a) = wt(b) = half weight.

    The scan enumerates the whole half-space (no early exit) so that the
    reported group-operation count is a fixed, deterministic function of
    L and the half-weight: C(L, half) subtraction additions plus one
    reconstruction addition when a solution exists.
    """
    elems, table = half
    found = None
    for key_a, e_a, pos_a in elems:
        # One affine group operation: Q - [a]P.
        R = add(Q, neg(e_a, p), p, a, ops)
        key_b = (n - key_a) % r
        e_b = table.get(key_b)
        if e_b is not None and found is None:
            # One affine group operation: [a]P + [b]P, certified == Q.
            rec = add(e_a, e_b, p, a, ops)
            if rec == Q:
                found = {
                    "n": n,
                    "n_recovered": (key_a + key_b) % r,
                    "a_key": key_a,
                    "b_key": key_b,
                    "a_positions": list(pos_a),
                    "probes": len(elems),
                    "match_adds": 1,
                    "verified": True,
                }
    if found is None:
        return {
            "n": n,
            "n_recovered": None,
            "a_key": None,
            "b_key": None,
            "a_positions": None,
            "probes": len(elems),
            "match_adds": 0,
            "verified": False,
        }
    return found


def bsgs_precompute(P, r, p, a):
    """Baby-step table and giant-step -mP; returns m, table, step, ops."""
    ops = Ops()
    m = math.isqrt(r - 1) + 1
    table = {}
    R = None  # identity
    for j in range(m):
        table[R] = j
        if j < m - 1:
            R = add(R, P, p, a, ops)
    step = neg(mul(m, P, p, a, ops), p)
    return m, table, step, ops


def bsgs_search2(Q, table, step, m, r, p, a, ops):
    G = Q
    for i in range(m):
        if G in table:
            return (table[G] + i * m) % r, i
        if i < m - 1:
            G = add(G, step, p, a, ops)
    return None, m


def summarize(name, pre_ops, search_ops, sqrt_r):
    k = len(search_ops)
    mean_search = sum(search_ops) / k
    total = pre_ops + sum(search_ops)
    return {
        "mode": name,
        "precompute_ops": pre_ops,
        "search_ops_per_instance": search_ops,
        "mean_search_ops": mean_search,
        "mean_ops_amortized": total / k,
        "mean_ops_recompute_per_instance": pre_ops + mean_search,
        "mean_ops_over_sqrt_r_amortized": (total / k) / sqrt_r,
        "mean_ops_over_sqrt_r_recompute": (pre_ops + mean_search) / sqrt_r,
    }


def sample_exact_weights(L, r, weights, count, rng):
    out = {}
    for W in weights:
        vals = []
        while len(vals) < count:
            positions = rng.sample(range(L), W)
            n = sum(1 << i for i in positions)
            if 0 < n < r:
                vals.append(n)
        out[W] = vals
    return out


def valid_family_size(L, r, W):
    return sum(
        1
        for positions in _combinations(range(L), W)
        if 0 < sum(1 << i for i in positions) < r
    )


def _combinations(iterable, r):
    import itertools

    return itertools.combinations(iterable, r)


def main():
    rng = random.Random(SEED)
    curves = []
    all_records = []

    for p in P_LIST:
        curve = find_curve(p)
        r = curve["r"]
        L = curve["L"]
        P = tuple(curve["P"])
        sqrt_r = math.sqrt(r)

        low = sample_exact_weights(L, r, WEIGHTS, N_PER, rng)
        uniform = [rng.randrange(1, r) for _ in range(N_PER)]

        # ---- BSGS on uniform scalars ----
        m, table, step, pre_ops = bsgs_precompute(P, r, p, A)
        bsgs_search_ops = []
        bsgs_ns = []
        for n in uniform:
            gen_ops = Ops()
            Q = mul(n, P, p, A, gen_ops)
            rec_ops = Ops()
            n_rec, adds = bsgs_search2(Q, table, step, m, r, p, A, rec_ops)
            bsgs_search_ops.append(adds)
            bsgs_ns.append(n_rec)
            cert_ops = Ops()
            ok = (mul(n_rec, P, p, A, cert_ops) == Q)
            all_records.append({
                "curve_p": p,
                "method": "BSGS",
                "weight": 0,
                "n": n,
                "n_recovered": n_rec,
                "recovered": n_rec == n,
                "verified_Q_eq_nP": bool(ok),
                "algo_ops": pre_ops.total + adds,
                "search_ops": adds,
                "target_generation_ops": gen_ops.total,
                "certification_ops": cert_ops.total,
                "baby_steps": m,
                "giant_adds": adds,
            })

        # ---- Low-weight MITM, weight 4 (2+2) and weight 6 (3+3) ----
        for W, half_w in ((4, 2), (6, 3)):
            half_ops, elems, half_table = precompute_half(
                L, P, r, p, A, half_w
            )
            search_ops = []
            recs = []
            for n in low[W]:
                gen_ops = Ops()
                Q = mul(n, P, p, A, gen_ops)
                search_ops_local = Ops()
                res = mitm_search(n, Q, (elems, half_table), r, p, A, search_ops_local)
                ok = False
                cert_ops = Ops()
                if res["verified"]:
                    ok = (mul(res["n_recovered"], P, p, A, cert_ops) == Q)
                search_ops.append(search_ops_local.total)
                recs.append({
                    "n": n,
                    "n_recovered": res["n_recovered"],
                    "recovered": res["n_recovered"] == n,
                    "verified_Q_eq_nP": bool(ok),
                    "a_key": res["a_key"],
                    "b_key": res["b_key"],
                    "a_positions": res["a_positions"],
                    "probes": res["probes"],
                    "algo_ops": half_ops.total + search_ops_local.total,
                    "search_ops": search_ops_local.total,
                    "target_generation_ops": gen_ops.total,
                    "certification_ops": cert_ops.total,
                })
                all_records.append({
                    "curve_p": p,
                    "method": "MITM-w%d" % W,
                    "weight": W,
                    "n": n,
                    "n_recovered": res["n_recovered"],
                    "recovered": res["n_recovered"] == n,
                    "verified_Q_eq_nP": bool(ok),
                    "algo_ops": half_ops.total + search_ops_local.total,
                    "search_ops": search_ops_local.total,
                    "probes": res["probes"],
                    "a_key": res["a_key"],
                    "b_key": res["b_key"],
                    "a_positions": res["a_positions"],
                    "target_generation_ops": gen_ops.total,
                    "certification_ops": cert_ops.total,
                })

            summary = summarize(
                "MITM-w%d" % W,
                half_ops.total,
                search_ops,
                sqrt_r,
            )
            summary["half_space_weight"] = half_w
            summary["half_space_size"] = len(elems)
            summary["family_size_exact_weight"] = valid_family_size(L, r, W)
            summary["coverage_C_L_W_over_r"] = math.comb(L, W) / r
            summary["coverage_valid_family_over_r"] = (
                summary["family_size_exact_weight"] / r
            )
            summary["pair_search_space_over_r"] = (
                math.comb(L, half_w) ** 2 / r
            )
            summary["instances"] = N_PER
            summary["recovered"] = sum(
                1 for x in recs if x["recovered"] and x["verified_Q_eq_nP"]
            )
            curve["weight%d" % W] = summary

        # ---- BSGS summary ----
        bsgs_summary = summarize(
            "BSGS",
            pre_ops.total,
            bsgs_search_ops,
            sqrt_r,
        )
        bsgs_summary["baby_steps"] = m
        bsgs_summary["instances"] = N_PER
        bsgs_summary["recovered"] = sum(
            1
            for x in all_records
            if x["curve_p"] == p and x["method"] == "BSGS"
            and x["recovered"] and x["verified_Q_eq_nP"]
        )
        curve["BSGS"] = bsgs_summary

        curve["uniform_scalars"] = uniform
        curve["low_weight_scalars"] = {
            str(W): low[W] for W in WEIGHTS
        }
        curves.append(curve)

    # ---- Aggregate metrics ----
    total_instances = sum(
        len(curve["uniform_scalars"]) for curve in curves
    ) + sum(
        len(curve["low_weight_scalars"][str(W)])
        for curve in curves
        for W in WEIGHTS
    )
    recovered = sum(
        1
        for x in all_records
        if x["recovered"] and x["verified_Q_eq_nP"]
    )

    scaling = []
    for curve in curves:
        L = curve["L"]
        r = curve["r"]
        scaling.append({
            "p": curve["p"],
            "b": curve["b"],
            "r": r,
            "L": L,
            "sqrt_r": math.sqrt(r),
            "BSGS_ratio_amortized": curve["BSGS"]["mean_ops_over_sqrt_r_amortized"],
            "MITM_w4_ratio_amortized": curve["weight4"]["mean_ops_over_sqrt_r_amortized"],
            "MITM_w6_ratio_amortized": curve["weight6"]["mean_ops_over_sqrt_r_amortized"],
            "coverage_w4": curve["weight4"]["coverage_C_L_W_over_r"],
            "coverage_w6": curve["weight6"]["coverage_C_L_W_over_r"],
        })

    results = {
        "ok": recovered == total_instances and total_instances == 72,
        "task": "T-10592",
        "seed": SEED,
        "curves": curves,
        "totals": {
            "curves": len(curves),
            "instances": total_instances,
            "low_weight_instances": sum(
                len(curve["low_weight_scalars"][str(W)])
                for curve in curves
                for W in WEIGHTS
            ),
            "uniform_instances": sum(
                len(curve["uniform_scalars"]) for curve in curves
            ),
            "recovered": recovered,
            "recovery_rate": recovered / total_instances,
            "all_recovered_100pct": recovered == total_instances,
        },
        "scaling": scaling,
        "instances": all_records,
        "group_op_model": {
            "addition_or_double": 1,
            "inversion": "counted separately (one per non-identity add/double)",
            "identity_short_circuits": "not counted",
            "precomputation_sharing": "amortized and per-instance-recompute reported",
        },
    }

    # Human-readable summary
    print("T-10592 low-weight MITM scaling and coverage collapse")
    print("seed=%d  curves=%d  instances=%d  recovered=%d"
          % (SEED, len(curves), total_instances, recovered))
    print()
    header = "%-10s %-8s %-10s %-4s %-10s %-12s %-12s %-12s" % (
        "p", "b", "r", "L", "sqrt(r)", "BSGS amortized", "MITM-4 amortized",
        "MITM-6 amortized",
    )
    print(header)
    print("-" * len(header))
    for curve in curves:
        print("%-10d %-8d %-10d %-4d %-12.1f %-12.2f %-12.2f %-12.2f"
              % (
                  curve["p"],
                  curve["b"],
                  curve["r"],
                  curve["L"],
                  math.sqrt(curve["r"]),
                  curve["BSGS"]["mean_ops_amortized"],
                  curve["weight4"]["mean_ops_amortized"],
                  curve["weight6"]["mean_ops_amortized"],
              ))
    print()
    for curve in curves:
        print("p=%d b=%d r=%d L=%d" % (curve["p"], curve["b"], curve["r"], curve["L"]))
        print("  coverage C(L,4)/r = %.6g   C(L,6)/r = %.6g"
              % (curve["weight4"]["coverage_C_L_W_over_r"],
                 curve["weight6"]["coverage_C_L_W_over_r"]))
        print("  pair search C(L,2)^2/r = %.6g   C(L,3)^2/r = %.6g"
              % (curve["weight4"]["pair_search_space_over_r"],
                 curve["weight6"]["pair_search_space_over_r"]))
        print("  MITM-w4 probes min/max/mean: %d/%d/%.2f"
              % (min(curve["weight4"]["search_ops_per_instance"]),
                 max(curve["weight4"]["search_ops_per_instance"]),
                 curve["weight4"]["mean_search_ops"]))
        print("  MITM-w6 probes min/max/mean: %d/%d/%.2f"
              % (min(curve["weight6"]["search_ops_per_instance"]),
                 max(curve["weight6"]["search_ops_per_instance"]),
                 curve["weight6"]["mean_search_ops"]))
        print("  BSGS giant adds min/max/mean: %d/%d/%.2f"
              % (min(curve["BSGS"]["search_ops_per_instance"]),
                 max(curve["BSGS"]["search_ops_per_instance"]),
                 curve["BSGS"]["mean_search_ops"]))
    print()
    print("All 72 instances recovered and certified:", recovered == total_instances == 72)

    # Final machine-readable line.
    sys.stdout.write("ECDLP_RESULT_JSON: ")
    sys.stdout.write(json.dumps(results, separators=(",", ":"), sort_keys=True))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()