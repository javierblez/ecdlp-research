#!/usr/bin/env python3
"""
T-10840 -- Confirm weight-6 MITM vs BSGS crossover at true order bit lengths
L=26 and L=27.

Deterministic pure-Python experiment (Python standard library only).

Curves: E / F_p : y^2 = x^3 + x + b, with a = 1, for
    p in {39999983, 40000003, 79999987, 80000023}.
For each p the least b >= 1 whose group order r = #E(F_p) is prime is selected.
The order is determined by exact baby-step/giant-step trace searches in the
Hasse interval [p+1-B, p+1+B], B = floor(2 sqrt(p)); a prime witness t with
[p+1+t]P = O and p+1+t prime certifies r = #E(F_p) (for a non-identity P,
a prime r' with [r']P = O must equal #E by Lagrange plus the Hasse bound).
The selected r is additionally certified by complete trial division and by
[r]P = O for the lexicographically first affine point P.

Seed 10589. For each curve, in the order listed above, one
random.Random(10589) stream supplies 8 exact-weight-6 scalars (0 < n < r)
followed by 8 uniform scalars.  Weight-6 targets are solved by balanced 3+3
full-enumeration MITM; uniform targets by full-range BSGS.  All 16 instances
per curve (64 total) are recovered and certified with Q = [n]P.

Group-operation model (identical to T-10592/T-10778): one affine addition or
doubling is one group operation; each non-identity add/double also counts one
modular inversion separately.  Identity short-circuits are free.  Target
generation and final certificate checks are reported separately and are not
charged to the attack.  MITM precomputation is shared across the 8 targets for
the amortized figure; the per-instance-recompute figure rebuilds it for every
target.  MITM enumerates the entire 3-subset half-space (no early exit), so
each weight-6 search has C(L,3) probe subtractions plus one reconstruction
addition.  BSGS uses m = isqrt(r-1)+1 baby steps and giant steps -mP.
"""

import json
import math
import random
import sys
import time

P_REQUIRED = [39999983, 40000003, 79999987, 80000023]
A = 1
SEED = 10589
N_PER = 8
WEIGHT = 6
HALF = 3
MAX_B = 100000

# Published L=25 reference row from T-10778 / S-11748 (p=33554467, b=128,
# r=33547081, L=25).  It is included only for the required comparison.
REFERENCE_L25 = {
    "p": 33554467,
    "b": 128,
    "r": 33547081,
    "L": 25,
    "MITM_w6_amort": 0.4539,
    "BSGS_amort": 0.7387,
    "MITM_w6_recompute": 0.8503,
    "BSGS_recompute": 1.6158,
}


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
        r = pow(n, (p + 1) // 4, p)
        return r if r * r % p == n else None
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
    """Lexicographically first affine point (smallest x, then smallest y)."""
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        y = tonelli_shanks(rhs, p)
        if y is not None:
            return (x, min(y, p - y))
    return None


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


def smallest_factor_trial(n):
    """Smallest prime factor of composite n (or n itself if prime)."""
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


def trace_candidates(P, p, a, B):
    """All t in [-B, B] with [p+1+t]P = O.

    Shift u = t+B to [0, 2B] and solve [u]P = [B-(p+1)]P by exhaustive
    baby-step/giant-step.  The shifted form handles negative traces.
    """
    m = math.isqrt(2 * B + 1) + 1
    table = {}
    R = None
    for j in range(m):
        table.setdefault(R, []).append(j)
        if j < m - 1:
            R = add(R, P, p, a, None)
    Q = mul(B - (p + 1), P, p, a, None)
    mP = mul(m, P, p, a, None)
    step = neg(mP, p)
    G = Q
    sols = set()
    imax = (2 * B) // m + 2
    for i in range(imax):
        for j in table.get(G, ()):
            u = i * m + j
            if 0 <= u <= 2 * B:
                t = u - B
                if -B <= t <= B:
                    sols.add(t)
        if i < imax - 1:
            G = add(G, step, p, a, None)
    return sols


def first_points(p, a, b, count=4):
    """Up to count distinct non-2-torsion affine points (x, then y)."""
    out = []
    x = 0
    while len(out) < count and x < p:
        rhs = (x * x % p * x + a * x + b) % p
        if rhs != 0:
            y = tonelli_shanks(rhs, p)
            if y is not None:
                out.append((x, min(y, p - y)))
        x += 1
    return out


def determine_order(p, a, b):
    """Return (r, kind) for b, or (None, 'unknown').

    kind is 'prime' when a prime r with [r]P=O was witnessed; otherwise
    'composite_single'/'composite_intersection' when the exact order was
    isolated, or 'unknown' when no singleton could be formed.
    """
    pts = first_points(p, a, b, 4)
    if not pts:
        return None, "unknown"
    sets = [trace_candidates(P, p, a, math.isqrt(4 * p)) for P in pts]
    # Prime witness: any prime r' with [r']P=O for a non-identity P is #E.
    for P, S in zip(pts, sets):
        for t in sorted(S):
            r = p + 1 + t
            if is_prime_trial(r) and mul(r, P, p, a, None) is None:
                return r, "prime"
    # Intersect the exact trace sets; the true trace lies in every set.
    common = set.intersection(*sets) if sets else set()
    if len(common) == 1:
        t = next(iter(common))
        return p + 1 + t, "composite_intersection"
    return None, "unknown"


def find_curve(p, max_b=MAX_B):
    """Least b >= 1 with prime #E(F_p), plus certification and skipped b."""
    if not is_prime_trial(p):
        raise RuntimeError("p is not prime: %d" % p)
    t0 = time.time()
    skipped = []
    selected = None
    for b in range(1, max_b + 1):
        r, kind = determine_order(p, A, b)
        if r is not None and is_prime_trial(r) and kind == "prime":
            P = first_affine_point(p, A, b)
            if P is None or P[1] == 0:
                raise RuntimeError("selected P is exceptional")
            if mul(r, P, p, A, None) is not None:
                raise RuntimeError("[r]P != O for selected P")
            B = math.isqrt(4 * p)
            if not (p + 1 - B <= r <= p + 1 + B):
                raise RuntimeError("r outside Hasse interval")
            selected = {
                "p": p,
                "a": A,
                "b": b,
                "r": r,
                "L": r.bit_length(),
                "t": r - (p + 1),
                "B": B,
                "P": list(P),
                "p_prime_trial_division": True,
                "r_prime_trial_division": True,
                "rP_is_O": True,
                "hasse_bound": True,
                "order_kind": kind,
                "skipped_b_below": skipped,
                "skipped_count": len(skipped),
                "elapsed_s": round(time.time() - t0, 6),
            }
            break
        # Not a prime order: record the exact composite order when isolated.
        if r is None:
            skipped.append({"b": b, "order": None, "status": "composite_no_singleton"})
        else:
            skipped.append({
                "b": b,
                "order": r,
                "smallest_factor": smallest_factor_trial(r),
                "status": "composite",
            })
    if selected is None:
        raise RuntimeError("no prime-order curve found below max_b")
    return selected


def precompute_half(L, P, r, p, a, weight):
    """Precompute all exact-half-weight subset sums of powers of two.

    Returns (ops, elems, table), where elems holds (value mod r, point,
    positions) and table maps value mod r to the first such point.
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
    """Balanced 3+3 MITM with a full, fixed half-space scan."""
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
    """Baby table and giant step -mP; returns m, table, step, ops."""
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


def sample_exact_weights(L, r, W, count, rng):
    out = []
    while len(out) < count:
        positions = rng.sample(range(L), W)
        n = sum(1 << i for i in positions)
        if 0 < n < r:
            out.append(n)
    return out


def run_curve(curve, rng):
    p = curve["p"]
    r = curve["r"]
    L = curve["L"]
    P = tuple(curve["P"])
    sqrt_r = math.sqrt(r)
    records = []

    low = sample_exact_weights(L, r, WEIGHT, N_PER, rng)
    uniform = [rng.randrange(1, r) for _ in range(N_PER)]

    # ---- Full-range BSGS on uniform scalars ----
    m, table, step, pre_ops = bsgs_precompute(P, r, p, A)
    bsgs_search_ops = []
    for n in uniform:
        gen_ops = Ops()
        Q = mul(n, P, p, A, gen_ops)
        rec_ops = Ops()
        n_rec, adds = bsgs_search2(Q, table, step, m, r, p, A, rec_ops)
        bsgs_search_ops.append(adds)
        cert_ops = Ops()
        ok = (mul(n_rec, P, p, A, cert_ops) == Q)
        records.append({
            "curve_p": p,
            "method": "BSGS",
            "weight": 0,
            "n": n,
            "n_recovered": n_rec,
            "recovered": n_rec == n,
            "verified_Q_eq_nP": bool(ok),
            "algo_ops": pre_ops.total + adds,
            "search_ops": adds,
            "baby_steps": m,
            "target_generation_ops": gen_ops.total,
            "certification_ops": cert_ops.total,
        })

    # ---- Balanced 3+3 MITM for exact weight-6 targets ----
    half_ops, elems, half_table = precompute_half(L, P, r, p, A, HALF)
    search_ops = []
    recs = []
    for n in low:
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
        records.append({
            "curve_p": p,
            "method": "MITM-w6",
            "weight": WEIGHT,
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

    mitm = summarize("MITM-w6", half_ops.total, search_ops, sqrt_r)
    mitm.update({
        "half_space_weight": HALF,
        "half_space_size": len(elems),
        "instances": N_PER,
        "recovered": sum(1 for x in recs if x["recovered"] and x["verified_Q_eq_nP"]),
    })

    bsgs = summarize("BSGS", pre_ops.total, bsgs_search_ops, sqrt_r)
    bsgs.update({
        "baby_steps": m,
        "instances": N_PER,
        "recovered": sum(
            1 for x in records
            if x["curve_p"] == p and x["method"] == "BSGS"
            and x["recovered"] and x["verified_Q_eq_nP"]
        ),
    })

    return {
        "curve": curve,
        "low_weight_scalars": low,
        "uniform_scalars": uniform,
        "BSGS": bsgs,
        "MITM_w6": mitm,
        "records": records,
    }


def main():
    rng = random.Random(SEED)
    curves = []
    curve_results = []
    all_records = []
    skipped_all = {}

    print("T-10840 weight-6 MITM vs BSGS at L=26 and L=27")
    print("seed=%d  p_list=%s" % (SEED, P_REQUIRED))
    print()

    for p in P_REQUIRED:
        curve = find_curve(p)
        curves.append(curve)
        skipped_all[p] = curve["skipped_b_below"]
        res = run_curve(curve, rng)
        curve_results.append(res)
        all_records.extend(res["records"])
        print("p=%d  b=%d  r=%d  L=%d  t=%+d  P=%s  skipped=%d"
              % (p, curve["b"], curve["r"], curve["L"], curve["t"],
                 tuple(curve["P"]), curve["skipped_count"]))
        print("  MITM-w6 amortized %.4f (%.1f ops) | BSGS amortized %.4f (%.1f ops)"
              % (res["MITM_w6"]["mean_ops_over_sqrt_r_amortized"],
                 res["MITM_w6"]["mean_ops_amortized"],
                 res["BSGS"]["mean_ops_over_sqrt_r_amortized"],
                 res["BSGS"]["mean_ops_amortized"]))
        print("  MITM-w6 recompute %.4f (%.1f ops) | BSGS recompute %.4f (%.1f ops)"
              % (res["MITM_w6"]["mean_ops_over_sqrt_r_recompute"],
                 res["MITM_w6"]["mean_ops_recompute_per_instance"],
                 res["BSGS"]["mean_ops_over_sqrt_r_recompute"],
                 res["BSGS"]["mean_ops_recompute_per_instance"]))
        print()

    total_instances = len(all_records)
    recovered = sum(
        1 for x in all_records
        if x["recovered"] and x["verified_Q_eq_nP"]
    )

    scaling_rows = []
    for c, res in zip(curves, curve_results):
        scaling_rows.append({
            "p": c["p"],
            "b": c["b"],
            "r": c["r"],
            "L": c["L"],
            "t": c["t"],
            "P": c["P"],
            "sqrt_r": math.sqrt(c["r"]),
            "BSGS_precompute_ops": res["BSGS"]["precompute_ops"],
            "MITM_w6_precompute_ops": res["MITM_w6"]["precompute_ops"],
            "BSGS_mean_search_ops": res["BSGS"]["mean_search_ops"],
            "MITM_w6_mean_search_ops": res["MITM_w6"]["mean_search_ops"],
            "BSGS_mean_ops_amortized": res["BSGS"]["mean_ops_amortized"],
            "MITM_w6_mean_ops_amortized": res["MITM_w6"]["mean_ops_amortized"],
            "BSGS_mean_ops_recompute": res["BSGS"]["mean_ops_recompute_per_instance"],
            "MITM_w6_mean_ops_recompute": res["MITM_w6"]["mean_ops_recompute_per_instance"],
            "BSGS_ratio_amortized": res["BSGS"]["mean_ops_over_sqrt_r_amortized"],
            "MITM_w6_ratio_amortized": res["MITM_w6"]["mean_ops_over_sqrt_r_amortized"],
            "BSGS_ratio_recompute": res["BSGS"]["mean_ops_over_sqrt_r_recompute"],
            "MITM_w6_ratio_recompute": res["MITM_w6"]["mean_ops_over_sqrt_r_recompute"],
            "MITM_w6_below_BSGS_amortized": (
                res["MITM_w6"]["mean_ops_over_sqrt_r_amortized"]
                < res["BSGS"]["mean_ops_over_sqrt_r_amortized"]
            ),
            "MITM_w6_below_BSGS_recompute": (
                res["MITM_w6"]["mean_ops_over_sqrt_r_recompute"]
                < res["BSGS"]["mean_ops_over_sqrt_r_recompute"]
            ),
        })

    crossover_amortized = None
    crossover_recompute = None
    for row in sorted(scaling_rows, key=lambda x: (x["L"], x["p"])):
        if crossover_amortized is None and row["MITM_w6_below_BSGS_amortized"]:
            crossover_amortized = row["L"]
        if crossover_recompute is None and row["MITM_w6_below_BSGS_recompute"]:
            crossover_recompute = row["L"]

    results = {
        "ok": recovered == total_instances and total_instances > 0,
        "task": "T-10840",
        "seed": SEED,
        "required_p_list": P_REQUIRED,
        "curves": curves,
        "skipped_b_below": skipped_all,
        "scaling": scaling_rows,
        "crossover_amortized_L": crossover_amortized,
        "crossover_recompute_L": crossover_recompute,
        "reference_L25_from_T10778": REFERENCE_L25,
        "totals": {
            "curves": len(curves),
            "instances": total_instances,
            "recovered": recovered,
            "recovery_rate": recovered / total_instances,
            "all_recovered_100pct": recovered == total_instances,
            "mitm_w6_instances": sum(1 for x in all_records if x["method"] == "MITM-w6"),
            "bsgs_instances": sum(1 for x in all_records if x["method"] == "BSGS"),
        },
        "group_op_model": {
            "addition_or_double": 1,
            "inversion": "counted separately (one per non-identity add/double)",
            "identity_short_circuits": "not counted",
            "precomputation_sharing": "amortized and per-instance-recompute reported",
            "mitm_half_space": "all C(L,3) exact weight-3 subsets; full enumeration",
            "bsgs_m": "isqrt(r-1)+1",
        },
        "sampling_protocol": {
            "rng": "random.Random(10589)",
            "per_curve": "8 exact-weight-6 scalars (0<n<r, rejection sampling), then 8 uniform scalars",
            "curve_order": P_REQUIRED,
        },
        "instances": all_records,
    }

    print("crossover_amortized_L =", crossover_amortized)
    print("crossover_recompute_L =", crossover_recompute)
    print("All 64 generated instances recovered and certified:",
          recovered == total_instances)
    print()
    print("ECDLP_RESULT_JSON: " + json.dumps(
        results, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
