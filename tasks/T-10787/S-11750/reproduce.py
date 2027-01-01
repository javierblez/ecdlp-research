#!/usr/bin/env python3
"""
T-10787 -- Early-Exit MITM First-Match Ranks on Exact-Weight 4 and 6
Target Sets over Certified 18-22-bit Prime-Order Curves.

Method (mirrors the verified T-10779 / S-11690 work, derived_from):
Curves: E / F_p : y^2 = x^3 + x + b with a = 1; the same three
        certified 18-22-bit primes p in {262147, 1048583, 2097169}.
        For each p the least b >= 1 with prime r = #E(F_p) is selected,
        r is certified by a direct Euler-criterion point count and by
        complete trial division, and [r]P = O is verified.
Target sets: the same exact-weight 4 and 6 scalars (8 per curve per
        weight) sampled from one random.Random(10589) stream.
For each curve and weight W in {4, 6} the balanced MITM half-weight is
h = W/2 and half_space_size = C(L, h).  For every target both the
fixed-enumeration baseline (every target probes all C(L, h) subsets)
and the early-exit variant (scan the same half-space in the same order
and stop at the first verified match; the probe count is the number of
probes up to and including the matching one, i.e. the first-match
rank) are measured.
Criterion: the mean early-exit probe count must be below half of the
half_space_size for every curve and weight, and every instance must
be recovered with Q = [n]P.
"""
import json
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


def mitm_search(n, Q, half, r, p, a, ops, mode="full"):
    """Balanced MITM: n = a + b mod r with wt(a) = wt(b) = half weight.

    mode="full": enumerate the whole half-space (no early exit), so the
    probe count is the fixed C(L, half) for every target.

    mode="early": stop at the first verified match; the probe count is
    the number of probe additions performed up to and including the
    matching one.
    """
    elems, table = half
    found = None
    probes_done = 0
    for idx in range(len(elems)):
        key_a, e_a, pos_a = elems[idx]
        # One affine group operation: Q - [a]P.
        R = add(Q, neg(e_a, p), p, a, ops)
        probes_done = idx + 1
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
                    "probes": probes_done if mode == "early" else len(elems),
                    "match_adds": 1,
                    "verified": True,
                }
        if mode == "early" and found is not None:
            break
    if found is None:
        return {
            "n": n,
            "n_recovered": None,
            "a_key": None,
            "b_key": None,
            "a_positions": None,
            "probes": probes_done if mode == "early" else len(elems),
            "match_adds": 0,
            "verified": False,
        }
    return found


try:
    import numpy as np
except ImportError:
    np = None


def order_via_table(p, b, U, chi, chi_np):
    """#E(F_p) = p + 1 + sum_x chi((x^3 + a x + b) mod p), U precomputed."""
    if np is not None:
        t = (np.array(U, dtype=np.int64) + b) % p
        s = int(chi_np[t].sum())
    else:
        s = 0
        for u in U:
            t = u + b
            if t >= p:
                t -= p
            s += chi[t]
    return p + 1 + s


def find_curve(p):
    """Least b >= 1 with prime r = #E(F_p), plus certified P."""
    chi = make_legendre_table(p)
    U = [(x * x * x + A * x) % p for x in range(p)]
    chi_np = np.array(chi, dtype=np.int64) if np is not None else None
    for b in range(1, 100000):
        r = order_via_table(p, b, U, chi, chi_np)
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


def stat_of(vals):
    """count, min, max, mean, variance and median of a probe-count list."""
    k = len(vals)
    if k == 0:
        return {"count": 0, "min": None, "max": None, "mean": 0.0,
                "variance": 0.0, "median": None}
    mean = sum(vals) / k
    var = sum((v - mean) ** 2 for v in vals) / k
    s = sorted(vals)
    if k % 2 == 1:
        med = float(s[k // 2])
    else:
        med = (s[k // 2 - 1] + s[k // 2]) / 2.0
    return {"count": k, "min": min(vals), "max": max(vals), "mean": mean,
            "variance": var, "median": med}


def main():
    rng = random.Random(SEED)
    curves_out = []
    all_instance_recs = []
    criterion_all = True
    for p in P_LIST:
        curve = find_curve(p)
        r = curve["r"]
        L = curve["L"]
        P = tuple(curve["P"])
        low = sample_exact_weights(L, r, WEIGHTS, N_PER, rng)
        wout = {}
        for W in WEIGHTS:
            half_w = W // 2
            half_ops, elems, half_table = precompute_half(L, P, r, p, A, half_w)
            half_space_size = len(elems)
            base_probes = []
            early_probes = []
            base_search = []
            early_search = []
            recs = []
            for n in low[W]:
                gen_ops = Ops()
                Q = mul(n, P, p, A, gen_ops)
                cert_ops = Ops()
                cert_point = mul(n, P, p, A, cert_ops)
                ops_b = Ops()
                res_b = mitm_search(n, Q, (elems, half_table), r, p, A,
                                    ops_b, mode="full")
                ops_e = Ops()
                res_e = mitm_search(n, Q, (elems, half_table), r, p, A,
                                    ops_e, mode="early")
                ok = bool(
                    res_b["verified"] and res_b["n_recovered"] == n
                    and res_e["verified"] and res_e["n_recovered"] == n
                    and cert_point == Q
                )
                base_probes.append(res_b["probes"])
                early_probes.append(res_e["probes"])
                base_search.append(ops_b.total)
                early_search.append(ops_e.total)
                rec = {
                    "curve_p": p,
                    "weight": W,
                    "n": n,
                    "n_recovered": res_e["n_recovered"],
                    "recovered": bool(ok),
                    "verified_Q_eq_nP": bool(ok),
                    "mode": "early_exit",
                    "probes": res_e["probes"],
                    "search_ops": ops_e.total,
                    "a_key": res_e["a_key"],
                    "b_key": res_e["b_key"],
                    "a_positions": res_e["a_positions"],
                }
                recs.append(rec)
                all_instance_recs.append(rec)
            st = stat_of(early_probes)
            mean = st["mean"]
            half_space_median_rank = half_space_size / 2.0
            mean_below = bool(mean < half_space_size / 2.0)
            if not mean_below:
                criterion_all = False
            wout[str(W)] = {
                "mode": "MITM-early-exit",
                "weight": W,
                "half_space_weight": half_w,
                "half_space_size": half_space_size,
                "half_space_median_rank": half_space_median_rank,
                "baseline_probe_counts": base_probes,
                "baseline_probe_stats": stat_of(base_probes),
                "early_probe_counts": early_probes,
                "early_probe_stats": st,
                "mean": mean,
                "mean_minus_half_space_median_rank": mean - half_space_median_rank,
                "mean_below_half_of_half_space_size": mean_below,
                "baseline_search_ops_per_instance": base_search,
                "early_search_ops_per_instance": early_search,
                "precompute_ops": half_ops.total,
                "recovered": sum(1 for x in recs if x["recovered"]),
                "instances": len(recs),
            }
        curves_out.append({
            "p": p,
            "b": curve["b"],
            "r": r,
            "L": L,
            "P": list(P),
            "scalars": {str(W): low[W] for W in WEIGHTS},
            "weights": wout,
        })

    total_instances = len(all_instance_recs)
    recovered_ct = sum(1 for x in all_instance_recs if x["recovered"])
    recovery_ok = total_instances > 0 and recovered_ct == total_instances
    criterion_ok = criterion_all
    ok = bool(total_instances > 0 and recovery_ok and criterion_ok)

    results = {
        "ok": ok,
        "task": "T-10787",
        "seed": SEED,
        "curves": curves_out,
        "totals": {
            "curves": len(curves_out),
            "instances": total_instances,
            "recovered": recovered_ct,
            "recovery_rate": (recovered_ct / total_instances) if total_instances else 0.0,
            "all_recovered_100pct": recovery_ok,
            "criterion_mean_below_half_of_half_space_size": criterion_ok,
            "criterion_all_met": ok,
        },
        "instances": all_instance_recs,
        "group_op_model": {
            "addition_or_double": 1,
            "inversion": "counted separately (one per non-identity add/double)",
            "identity_short_circuits": "not counted",
            "precomputation_sharing": "amortized per curve/weight",
        },
    }

    print("T-10787 early-exit first-match rank vs half of half-space size")
    print("seed=%d  curves=%d  instances=%d  recovered=%d"
          % (SEED, len(curves_out), total_instances, recovered_ct))
    for curve in curves_out:
        for W in WEIGHTS:
            s = curve["weights"][str(W)]
            print("p=%d b=%d r=%d L=%d weight=%d half_space_size=%d"
                  % (curve["p"], curve["b"], curve["r"], curve["L"], W,
                     s["half_space_size"]))
            print("  baseline probe counts: %s" % (s["baseline_probe_counts"],))
            print("  early probe counts: %s" % (s["early_probe_counts"],))
            st = s["early_probe_stats"]
            print("  early probe min/max/mean/median: %s/%s/%.2f/%.2f"
                  % (st["min"], st["max"], st["mean"], st["median"]))
            print("  half_space_size/2 = %.2f ; early mean = %.2f ; mean below half of half_space_size: %s"
                  % (s["half_space_median_rank"], st["mean"],
                     s["mean_below_half_of_half_space_size"]))
            print("  early search ops per instance: %s"
                  % (s["early_search_ops_per_instance"],))
    print("All %d instances recovered and certified: %s"
          % (total_instances, recovery_ok))
    print("Mean below half of half_space_size for every curve and weight: %s"
          % criterion_ok)

    sys.stdout.write("ECDLP_RESULT_JSON: ")
    sys.stdout.write(json.dumps(results, separators=(",", ":"), sort_keys=True))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
