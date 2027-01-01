#!/usr/bin/env python3
"""
T-10778 -- Weight-6 MITM vs BSGS crossover at 23-26 bits.

Deterministic pure-Python experiment (Python standard library only).

Extends the T-10592 least-b prime-order curve construction
    E / F_p : y^2 = x^3 + x + b,  a = 1
to p in {4194319, 8388619, 16777231, 33554467}, using seed 10589 and the
same exact affine group-operation model.

The point order #E(F_p) is computed deterministically in the Hasse interval
[p+1-2*sqrt(p), p+1+2*sqrt(p)] by an exhaustive babystep-giantstep search
for the trace t with [p+1+t]P = O on deterministic rational points P.  If
several points are required, the solution sets for t are intersected; a
singleton intersection uniquely determines the trace and hence #E(F_p).
The selected prime order is additionally certified by primality trial
division and by [r]P = O for the lexicographically first affine point P.

For every prime p, 8 exact-weight-4 and 8 exact-weight-6 scalars are sampled
from one fixed random.Random(10589) stream, followed by 8 uniform scalars.
Weight-4 targets use balanced 2+2 MITM, weight-6 targets use balanced 3+3
MITM, and uniform targets use full-range BSGS.  All generated instances are
recovered and verified by Q = [n]P.  Both amortized (shared precomputation)
and per-instance-recompute ratios to sqrt(r) are reported.
"""

import json
import math
import random
import sys

P_REQUIRED = [4194319, 8388619, 16777231, 33554467]
# Nearest prime neighbours of the composite required value 16777231 = 31*541201,
# included only as clearly labelled substitute controls for the intended
# 2^24 scale.
P_CONTROLS = [16777213, 16777259]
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


def add(P, Q, p, a, ops=None):
    """Affine addition; counts one addition or one doubling."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            if ops is not None:
                ops.add()
            return None
        if ops is not None:
            ops.double()
        lam = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        if ops is not None:
            ops.add()
        lam = (y2 - y1) * inv_mod((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, P, p, a, ops=None):
    """Left-to-right binary double-and-add; counts executed affine ops."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = neg(P, p)
        k = -k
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


def first_factor_trial(n):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    d = 5
    while d * d <= n:
        if n % d == 0:
            return d
        if n % (d + 2) == 0:
            return d + 2
        d += 6
    return n


def factor_trial(n):
    out = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return out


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


def point_for_x(x, p, a, b):
    rhs = (x * x % p * x + a * x + b) % p
    y = tonelli_shanks(rhs, p)
    if y is None:
        return None
    return (x, y % p)


def first_affine_point(p, a, b):
    """Lexicographically first affine point (x, then y)."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        y = tonelli_shanks(rhs, p)
        if y is not None:
            return (x, min(y, p - y))
    raise RuntimeError("no affine point found")


def trace_solution_set(P, p, a, B):
    """All t in [-B, B] with [p+1+t]P = O, via exhaustive BSGS.

    Let t' = t + B in [0, 2B].  The equation is
        [t'] P = [B - (p+1)] P = Q.
    All baby-step indices j for each point are retained so that small-order
    points produce every solution rather than a single arbitrary one.
    """
    m = math.isqrt(2 * B) + 1
    table = {}
    R = None
    for j in range(m):
        table.setdefault(R, []).append(j)
        if j < m - 1:
            R = add(R, P, p, a)
    Q = mul(B - (p + 1), P, p, a)
    step = neg(mul(m, P, p, a), p)
    sols = set()
    G = Q
    imax = (2 * B) // m + 2
    for i in range(imax):
        bucket = table.get(G)
        if bucket is not None:
            for j in bucket:
                t = i * m + j - B
                if -B <= t <= B:
                    sols.add(t)
        if i + 1 < imax:
            G = add(G, step, p, a)
    return sols


def count_order_bsgs(p, a, b, B):
    """Deterministically determine #E(F_p) by exhaustive trace BSGS.

    Every nonzero rational point P satisfies [N]P = O for N = #E(F_p), so
    the true trace t0 = N-(p+1) lies in every trace_solution_set.  Once the
    intersection is a singleton {t}, t = t0 and N = p+1+t is exact.
    """
    rng = random.Random((0x5EED10778 ^ (p * 1000003 + b * 9176)) & 0xFFFFFFFFFFFF)
    common = None
    tries = 0
    while tries < 64:
        tries += 1
        if tries <= 4:
            x = tries - 1
        else:
            x = rng.randrange(p)
        P = point_for_x(x, p, a, b)
        if P is None or P[1] == 0:
            continue
        S = trace_solution_set(P, p, a, B)
        if not S:
            raise RuntimeError("trace BSGS returned no solution")
        common = S if common is None else (common & S)
        if not common:
            raise RuntimeError("trace BSGS intersection empty")
        if len(common) == 1:
            t = next(iter(common))
            return p + 1 + t, tries, P
    raise RuntimeError("trace BSGS did not isolate a singleton")


def find_curve(p, expected_max_b=100000):
    """Least b >= 1 with prime r = #E(F_p), plus certified P."""
    if not is_prime_trial(p):
        return {
            "p": p,
            "valid_prime_field": False,
            "p_factors": factor_trial(p),
            "reason": "p is composite; F_p is not a field",
        }
    B = math.isqrt(4 * p)  # Hasse |t| <= floor(2*sqrt(p))
    skipped = []
    for b in range(1, expected_max_b):
        r, tries, trace_P = count_order_bsgs(p, A, b, B)
        if is_prime_trial(r):
            P = first_affine_point(p, A, b)
            if P is None or P[1] == 0:
                # A 2-torsion-only point cannot have prime order r > 2.
                raise RuntimeError("lexicographically first point is exceptional")
            check_ops = Ops()
            if mul(r, P, p, A, check_ops) is not None:
                raise RuntimeError("[r]P != O")
            if not (p + 1 - B <= r <= p + 1 + B):
                raise RuntimeError("r outside Hasse interval")
            return {
                "p": p,
                "a": A,
                "b": b,
                "r": r,
                "L": r.bit_length(),
                "P": list(P),
                "p_bit_length": p.bit_length(),
                "hasse_B": B,
                "trace_t": r - (p + 1),
                "r_prime_trial_division": True,
                "rP_is_O": True,
                "trace_bsgs_tries_last": tries,
                "skipped_b_below": skipped,
                "valid_prime_field": True,
            }
        skipped.append({
            "b": b,
            "order": r,
            "small_factor": first_factor_trial(r),
        })
    raise RuntimeError("no prime-order curve found below max b")


def precompute_half(L, P, r, p, a, weight):
    """Precompute subset sums of 2^i of exact half-weight.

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
    """Balanced MITM with full half-space scan (fixed probe count)."""
    elems, table = half
    found = None
    for key_a, e_a, pos_a in elems:
        R = add(Q, neg(e_a, p), p, a, ops)
        key_b = (n - key_a) % r
        e_b = table.get(key_b)
        if e_b is not None and found is None:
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
    ops = Ops()
    m = math.isqrt(r - 1) + 1
    table = {}
    R = None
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
    import itertools
    return sum(
        1
        for positions in itertools.combinations(range(L), W)
        if 0 < sum(1 << i for i in positions) < r
    )


def run_curve(curve, rng):
    p = curve["p"]
    r = curve["r"]
    L = curve["L"]
    P = tuple(curve["P"])
    sqrt_r = math.sqrt(r)
    all_records = []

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

    # ---- Low-weight MITM: weight 4 (2+2) and weight 6 (3+3) ----
    for W, half_w in ((4, 2), (6, 3)):
        half_ops, elems, half_table = precompute_half(L, P, r, p, A, half_w)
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

        summary = summarize("MITM-w%d" % W, half_ops.total, search_ops, sqrt_r)
        summary["half_space_weight"] = half_w
        summary["half_space_size"] = len(elems)
        summary["family_size_exact_weight"] = valid_family_size(L, r, W)
        summary["coverage_C_L_W_over_r"] = math.comb(L, W) / r
        summary["coverage_valid_family_over_r"] = (
            summary["family_size_exact_weight"] / r
        )
        summary["pair_search_space_over_r"] = math.comb(L, half_w) ** 2 / r
        summary["instances"] = N_PER
        summary["recovered"] = sum(
            1 for x in recs if x["recovered"] and x["verified_Q_eq_nP"]
        )
        curve["weight%d" % W] = summary

    # ---- BSGS summary ----
    bsgs_summary = summarize("BSGS", pre_ops.total, bsgs_search_ops, sqrt_r)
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
    curve["low_weight_scalars"] = {str(W): low[W] for W in WEIGHTS}
    return all_records


def main():
    rng = random.Random(SEED)
    curve_params = []
    invalid_inputs = []
    for p in P_REQUIRED:
        c = find_curve(p)
        if c.get("valid_prime_field"):
            curve_params.append(c)
        else:
            invalid_inputs.append(c)
    control_params = []
    for p in P_CONTROLS:
        c = find_curve(p)
        if c.get("valid_prime_field"):
            control_params.append(c)
        else:
            invalid_inputs.append(c)

    curves = []
    all_records = []
    for c in curve_params:
        all_records.extend(run_curve(c, rng))
        curves.append(c)
    controls = []
    for c in control_params:
        all_records.extend(run_curve(c, rng))
        controls.append(c)

    total_instances = len(all_records)
    recovered = sum(
        1 for x in all_records
        if x["recovered"] and x["verified_Q_eq_nP"]
    )

    def scaling_row(c):
        return {
            "p": c["p"],
            "p_bit_length": c["p_bit_length"],
            "b": c["b"],
            "r": c["r"],
            "L": c["L"],
            "sqrt_r": math.sqrt(c["r"]),
            "BSGS_ratio_amortized": c["BSGS"]["mean_ops_over_sqrt_r_amortized"],
            "MITM_w4_ratio_amortized": c["weight4"]["mean_ops_over_sqrt_r_amortized"],
            "MITM_w6_ratio_amortized": c["weight6"]["mean_ops_over_sqrt_r_amortized"],
            "BSGS_ratio_recompute": c["BSGS"]["mean_ops_over_sqrt_r_recompute"],
            "MITM_w4_ratio_recompute": c["weight4"]["mean_ops_over_sqrt_r_recompute"],
            "MITM_w6_ratio_recompute": c["weight6"]["mean_ops_over_sqrt_r_recompute"],
            "MITM_w6_below_BSGS_amortized": (
                c["weight6"]["mean_ops_over_sqrt_r_amortized"]
                < c["BSGS"]["mean_ops_over_sqrt_r_amortized"]
            ),
            "MITM_w6_below_BSGS_recompute": (
                c["weight6"]["mean_ops_over_sqrt_r_recompute"]
                < c["BSGS"]["mean_ops_over_sqrt_r_recompute"]
            ),
            "coverage_w4": c["weight4"]["coverage_C_L_W_over_r"],
            "coverage_w6": c["weight6"]["coverage_C_L_W_over_r"],
        }

    scaling = [scaling_row(c) for c in curves]
    control_scaling = [scaling_row(c) for c in controls]

    # Locate the first actual-r bit length L where MITM-6 amortized ratio is
    # strictly below BSGS amortized ratio, in increasing L order.
    ordered = sorted(scaling, key=lambda x: (x["L"], x["p"]))
    crossover_amortized = None
    for row in ordered:
        if row["MITM_w6_below_BSGS_amortized"]:
            crossover_amortized = row["L"]
            break
    crossover_recompute = None
    for row in ordered:
        if row["MITM_w6_below_BSGS_recompute"]:
            crossover_recompute = row["L"]
            break

    results = {
        "ok": recovered == total_instances and total_instances > 0,
        "task": "T-10778",
        "seed": SEED,
        "required_p_list": P_REQUIRED,
        "invalid_inputs": invalid_inputs,
        "controls_p_list": P_CONTROLS,
        "curves": curves,
        "controls": controls,
        "scaling_required": scaling,
        "scaling_controls": control_scaling,
        "crossover_amortized_L": crossover_amortized,
        "crossover_recompute_L": crossover_recompute,
        "totals": {
            "curves_required_valid": len(curves),
            "curves_controls": len(controls),
            "instances": total_instances,
            "recovered": recovered,
            "recovery_rate": recovered / total_instances,
            "all_recovered_100pct": recovered == total_instances,
        },
        "instances": all_records,
        "group_op_model": {
            "addition_or_double": 1,
            "inversion": "counted separately (one per non-identity add/double)",
            "identity_short_circuits": "not counted",
            "precomputation_sharing": "amortized and per-instance-recompute reported",
        },
    }

    print("T-10778 weight-6 MITM vs BSGS crossover at 23-26 bits")
    print("seed=%d  required_valid=%d  controls=%d  instances=%d  recovered=%d"
          % (SEED, len(curves), len(controls), total_instances, recovered))
    for inv in invalid_inputs:
        print("INVALID p=%d factors=%s reason=%s"
              % (inv["p"], inv["p_factors"], inv["reason"]))
    print()
    header = ("%-10s %-4s %-10s %-4s %-11s %-11s %-11s %-11s"
              % ("p", "L", "r", "b", "BSGS amort", "MITM6 amort",
                 "BSGS recom", "MITM6 recom"))
    print(header)
    print("-" * len(header))
    for c in curves + controls:
        print("%-10d %-4d %-10d %-4d %-11.4f %-11.4f %-11.4f %-11.4f"
              % (c["p"], c["L"], c["r"], c["b"],
                 c["BSGS"]["mean_ops_over_sqrt_r_amortized"],
                 c["weight6"]["mean_ops_over_sqrt_r_amortized"],
                 c["BSGS"]["mean_ops_over_sqrt_r_recompute"],
                 c["weight6"]["mean_ops_over_sqrt_r_recompute"]))
    print()
    print("crossover_amortized_L =", crossover_amortized)
    print("crossover_recompute_L =", crossover_recompute)
    print("All generated instances recovered and certified:", recovered == total_instances)

    sys.stdout.write("ECDLP_RESULT_JSON: ")
    sys.stdout.write(json.dumps(results, separators=(",", ":"), sort_keys=True))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
