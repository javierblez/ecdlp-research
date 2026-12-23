#!/usr/bin/env python3
"""T-7423: canonical-min x high-bit jump partition on G6 class walks.

Pure-stdlib deterministic experiment.  Prints a compact JSON summary.
"""
import hashlib
import json
import math
import sys

# ---------------------------------------------------------------------------
# Parameters fixed by the protocol / pre-registration
# ---------------------------------------------------------------------------
BITS_LIST = (18, 20, 22)
TARGET_COUNTS = {18: 100, 20: 60, 22: 30}
J_LIST = (32, 64)
KEYS = ("x_canon_high", "x_canon_mod", "u_mod", "hash_u")
CENSUS_SAMPLES = 100000
MAX_RESTARTS = 128          # restart cap: at most 129 attempts per target/key
BOOTSTRAP_B = 5000
BOOTSTRAP_SEED = 7423

# ---------------------------------------------------------------------------
# Small deterministic utilities
# ---------------------------------------------------------------------------

def is_prime(n):
    """Exact trial-division primality for the 18--22 bit numbers here."""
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


def splitmix64(x):
    mask = (1 << 64) - 1
    x = (x + 0x9E3779B97F4A7C15) & mask
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
    return z ^ (z >> 31)


def splitmix_stream(seed):
    x = seed & ((1 << 64) - 1)
    while True:
        x = (x + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = x
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        yield z ^ (z >> 31)


def digest_seed(label):
    return int.from_bytes(hashlib.sha256(label.encode("ascii")).digest()[:8], "big")


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic on y^2 = x^3 + b over F_p
# ---------------------------------------------------------------------------

def sqrt_mod(a, p):
    """Square root mod p for the experiment's primes (all p = 3 mod 4)."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    return pow(a, (p + 1) // 4, p)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    if k == 0 or P is None:
        return None
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def trace_candidates(p):
    """All six possible traces/orders of j=0 twists via 4p = A^2 + 27 B^2."""
    out = set()
    lim = math.isqrt((4 * p) // 27) + 1
    for B in range(lim + 1):
        A2 = 4 * p - 27 * B * B
        if A2 < 0:
            continue
        A = math.isqrt(A2)
        if A * A != A2:
            continue
        if A % 3 != 1:
            A = -A
        if A % 3 != 1:
            continue
        traces = {A, -A}
        if (A + 9 * B) % 2 == 0:
            traces |= {
                (A + 9 * B) // 2,
                (A - 9 * B) // 2,
                (-A + 9 * B) // 2,
                (-A - 9 * B) // 2,
            }
        for t in traces:
            if t * t <= 4 * p:
                n = p + 1 - t
                if n > 0:
                    out.add(n)
    return sorted(out)


def find_point(p, b):
    for x in range(1, 2000):
        rhs = (x * x % p * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    return None


def certify_curve(bits):
    label = f"T-7423|fresh-curve-v1|{bits}"
    h = digest_seed(label)
    lo = 1 << (bits - 1)
    hi = 1 << bits
    start = lo + (hi - lo) // 2 + h % ((hi - lo) // 2)
    p = start | 1
    p += (7 - p) % 12                  # fresh p = 7 mod 12 (also p = 1 mod 3)

    while True:
        if is_prime(p):
            prime_cands = [r for r in trace_candidates(p) if is_prime(r)]
            for r in sorted(prime_cands, reverse=True):
                # Hasse uniqueness: r | #E and 2r outside Hasse interval => #E = r
                if (2 * r - (p + 1)) <= 0:
                    continue
                if (2 * r - (p + 1)) ** 2 <= 4 * p:
                    continue
                for b in range(1, 200):
                    if b % p == 0:
                        continue
                    P = find_point(p, b)
                    if P is None:
                        continue
                    if ec_mul(r, P, p) is not None:
                        continue
                    beta = None
                    for g in range(2, 100):
                        z = pow(g, (p - 1) // 3, p)
                        if z != 1:
                            beta = z
                            break
                    lam = None
                    for g in range(2, 100):
                        z = pow(g, (r - 1) // 3, r)
                        if z != 1 and (z * z + z + 1) % r == 0:
                            lam = z
                            break
                    phiP = ((beta * P[0]) % p, P[1])
                    if ec_mul(lam, P, p) != phiP:
                        lam2 = lam * lam % r
                        assert ec_mul(lam2, P, p) == phiP
                        lam = lam2
                    # Certificates checked unconditionally.
                    assert is_prime(p) and p % 3 == 1
                    assert is_prime(r) and math.gcd(b, p) == 1
                    assert (beta * beta + beta + 1) % p == 0 and beta != 1
                    assert (lam * lam + lam + 1) % r == 0 and lam != 1
                    assert (P[1] * P[1] - P[0] ** 3 - b) % p == 0
                    assert ec_mul(r, P, p) is None
                    assert phiP == ec_mul(lam, P, p)
                    assert (2 * r > p + 1 + 2 * math.isqrt(p) + 2)
                    return {
                        "bits": bits,
                        "seed": label,
                        "p": p,
                        "b": b,
                        "r": r,
                        "trace": p + 1 - r,
                        "beta": beta,
                        "lambda": lam,
                        "P": [P[0], P[1]],
                    }
        p += 12


# ---------------------------------------------------------------------------
# G6 canonicalization and keys
# ---------------------------------------------------------------------------

def canonicalize(P, p, beta, beta2, lam, r):
    """Return (canonical point, unit u) with canonical point = [u] * P."""
    if P is None:
        return None, 0
    x, y = P
    x1 = beta * x % p
    x2 = beta2 * x % p
    if x <= x1 and x <= x2:
        i, xc = 0, x
    elif x1 <= x2:
        i, xc = 1, x1
    else:
        i, xc = 2, x2
    if 2 * y < p:
        s, yc = 1, y
    else:
        s, yc = -1, p - y
    if i == 0:
        li = 1
    elif i == 1:
        li = lam
    else:
        li = lam * lam % r
    u = li if s == 1 else (-li) % r
    return (xc, yc), u


def hash_key(u, J):
    # stated hash: SHA-256 of 8-byte big-endian u; first 8 digest bytes mod J
    d = hashlib.sha256(u.to_bytes(8, "big")).digest()
    return int.from_bytes(d[:8], "big") % J


def key_value(name, J, x, p):
    if name == "x_canon_high":
        return (J * x) // p
    if name == "x_canon_mod":
        return x % J
    u = (x * x % p) * x % p
    if name == "u_mod":
        return u % J
    if name == "hash_u":
        return hash_key(u, J)
    raise ValueError(name)


# ---------------------------------------------------------------------------
# Partition census
# ---------------------------------------------------------------------------

def partition_stats(counts, J):
    N = sum(counts.values())
    ps = [counts.get(j, 0) / N for j in range(J)]
    eff = 1.0 / sum(v * v for v in ps)
    tv = 0.5 * sum(abs(v - 1.0 / J) for v in ps)
    return {"effective": round(eff, 6), "eff_over_J": round(eff / J, 6),
            "tv": round(tv, 6), "N": N}


def partition_census(curve):
    p, b, beta = curve["p"], curve["b"], curve["beta"]
    beta2 = beta * beta % p
    counts = {J: {name: {} for name in KEYS} for J in J_LIST}
    cache = {}  # canonical x -> multiplicity (sample weights)

    if curve["bits"] == 18:
        mode = "exhaustive"
        n_orb = 0
        for x in range(1, p):
            rhs = (x * x % p * x + b) % p
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            x1 = x * beta % p
            x2 = x * beta2 % p
            if x < x1 and x < x2:
                n_orb += 1
                cache[x] = cache.get(x, 0) + 1
    else:
        mode = "sampled"
        stream = splitmix_stream(digest_seed(f"T-7423|census|{curve['bits']}|{p}"))
        n_orb = 0
        target = CENSUS_SAMPLES
        while n_orb < target:
            x = 1 + next(stream) % (p - 1)
            rhs = (x * x % p * x + b) % p
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            x1 = x * beta % p
            x2 = x * beta2 % p
            xc = min(x, x1, x2)
            cache[xc] = cache.get(xc, 0) + 1
            n_orb += 1

    for xc, mult in cache.items():
        # Precompute invariant u once; keys for every J.
        u = (xc * xc % p) * xc % p
        for J in J_LIST:
            vals = {
                "x_canon_high": (J * xc) // p,
                "x_canon_mod": xc % J,
                "u_mod": u % J,
                "hash_u": hash_key(u, J),
            }
            for name, idx in vals.items():
                d = counts[J][name]
                d[idx] = d.get(idx, 0) + mult

    out = {}
    for J in J_LIST:
        out[str(J)] = {name: partition_stats(counts[J][name], J) for name in KEYS}
    return {"mode": mode, "orbit_representatives": n_orb, "results": out}


# ---------------------------------------------------------------------------
# Paired G6 adding walks
# ---------------------------------------------------------------------------

def make_targets(curve):
    r = curve["r"]
    out = []
    for ti in range(TARGET_COUNTS[curve["bits"]]):
        stream = splitmix_stream(digest_seed(f"T-7423|target|{curve['bits']}|{ti}"))
        n = 1 + next(stream) % (r - 1)
        out.append(n)
    return out


def make_jump_coeffs(curve, J):
    r = curve["r"]
    stream = splitmix_stream(digest_seed(f"T-7423|jumps|{curve['bits']}|{J}|{curve['p']}"))
    return [(1 + next(stream) % (r - 1), 1 + next(stream) % (r - 1))
            for _ in range(J)]


def make_start_pair(curve, ti, attempt):
    r = curve["r"]
    stream = splitmix_stream(digest_seed(
        f"T-7423|start|{curve['bits']}|{ti}|{attempt}"))
    a = 1 + next(stream) % (r - 1)
    b = 1 + next(stream) % (r - 1)
    return a, b


def run_walk(curve, J, coeffs, keyname, Q, ti, jp, start_cache):
    """One paired target/key/J trial, restarting on degenerate collisions."""
    p, r = curve["p"], curve["r"]
    P = tuple(curve["P"])
    beta = curve["beta"]
    beta2 = beta * beta % p
    lam = curve["lambda"]
    max_steps = 32 * math.isqrt(r)

    total_adds = 0
    restarts = 0
    infinity_hits = 0
    same_orbit_hits = 0
    equal_b_hits = 0
    step_cap_hits = 0

    for attempt_idx in range(MAX_RESTARTS + 1):
        # Starts are cached by (ti, attempt_idx) and shared across keys/J.
        skey = (ti, attempt_idx)
        if skey not in start_cache:
            a0, b0 = make_start_pair(curve, ti, attempt_idx)
            R = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
            if R is None:
                start_cache[skey] = (None, 0, 0)
            else:
                C0, u0 = canonicalize(R, p, beta, beta2, lam, r)
                start_cache[skey] = (C0, u0 * a0 % r, u0 * b0 % r)
        C, a, b = start_cache[skey]
        attempts_so_far = attempt_idx + 1
        if C is None:
            infinity_hits += 1
            if attempt_idx == MAX_RESTARTS:
                return {"solved": False, "censored": True, "reason": "restart_cap",
                        "additions": total_adds, "restarts": restarts,
                        "attempts": attempts_so_far, "infinity": infinity_hits,
                        "same_orbit": same_orbit_hits, "equal_b": equal_b_hits,
                        "step_cap": step_cap_hits}
            restarts += 1
            continue

        visited = {C[0]: (a, b)}
        prev_x = C[0]
        steps = 0
        outcome = None
        while steps < max_steps:
            x = C[0]
            j = key_value(keyname, J, x, p)
            da, db = coeffs[j]
            C2 = ec_add(C, jp[j], p)
            steps += 1
            total_adds += 1
            if C2 is None:
                outcome = ("infinity", None)
                break
            a = (a + da) % r
            b = (b + db) % r
            C, mu = canonicalize(C2, p, beta, beta2, lam, r)
            a = a * mu % r
            b = b * mu % r
            xc = C[0]
            if xc in visited:
                a_prev, b_prev = visited[xc]
                db_diff = (b - b_prev) % r
                da_diff = (a - a_prev) % r
                if db_diff == 0:
                    if xc == prev_x:
                        same_orbit_hits += 1
                        outcome = ("same_orbit", None)
                    else:
                        equal_b_hits += 1
                        outcome = ("equal_b", None)
                    break
                # non-degenerate collision: da_diff + db_diff*n = 0 mod r
                n = (-da_diff) * pow(db_diff, -1, r) % r
                Qcheck = ec_mul(n, P, p)
                if Qcheck != Q:
                    raise AssertionError(
                        f"recovery check failed bits={curve['bits']} J={J} "
                        f"key={keyname} target={ti}")
                outcome = ("solved", n)
                break
            visited[xc] = (a, b)
            prev_x = xc

        if outcome is None:
            step_cap_hits += 1
            return {"solved": False, "censored": True, "reason": "step_cap",
                    "additions": total_adds, "restarts": restarts,
                    "attempts": attempts_so_far, "infinity": infinity_hits,
                    "same_orbit": same_orbit_hits, "equal_b": equal_b_hits,
                    "step_cap": step_cap_hits}

        kind, n = outcome
        if kind == "solved":
            return {"solved": True, "censored": False, "reason": "solved",
                    "additions": total_adds, "restarts": restarts,
                    "attempts": attempts_so_far, "n": n, "infinity": infinity_hits,
                    "same_orbit": same_orbit_hits, "equal_b": equal_b_hits,
                    "step_cap": step_cap_hits}
        if kind == "infinity":
            infinity_hits += 1
        if attempt_idx == MAX_RESTARTS:
            return {"solved": False, "censored": True, "reason": "restart_cap",
                    "additions": total_adds, "restarts": restarts,
                    "attempts": attempts_so_far, "infinity": infinity_hits,
                    "same_orbit": same_orbit_hits, "equal_b": equal_b_hits,
                    "step_cap": step_cap_hits}
        restarts += 1

    raise RuntimeError("unreachable")


def quantile(xs, q):
    # 0.5*(n-1) interpolation for medians; nearest-rank-like for small arrays
    if not xs:
        return None
    ys = sorted(xs)
    pos = q * (len(ys) - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return ys[lo]
    w = pos - lo
    return ys[lo] * (1 - w) + ys[hi] * w


def paired_bootstrap_ratio(vals_a, vals_b, B, seed):
    n = len(vals_a)
    stream = splitmix_stream(seed)
    ratios = []
    for _ in range(B):
        sa = 0
        sb = 0
        for _ in range(n):
            idx = next(stream) % n
            sa += vals_a[idx]
            sb += vals_b[idx]
        ratios.append(sa / sb)
    ratios.sort()
    lo = quantile(ratios, 0.025)
    hi = quantile(ratios, 0.975)
    return lo, hi


def run_walks(curve):
    p, r = curve["p"], curve["r"]
    P = tuple(curve["P"])
    ns = make_targets(curve)
    Qs = [ec_mul(n, P, p) for n in ns]

    # [da]P is fixed per curve and J; [db]Q is fixed per target and J.
    Pjumps_by_J = {}
    coeffs_by_J = {}
    for J in J_LIST:
        coeffs = make_jump_coeffs(curve, J)
        coeffs_by_J[J] = coeffs
        Pjumps_by_J[J] = [ec_mul(da, P, p) for da, _ in coeffs]

    records = {J: {key: [] for key in KEYS} for J in J_LIST}
    start_cache = {}

    for ti, (n, Q) in enumerate(zip(ns, Qs)):
        for J in J_LIST:
            coeffs = coeffs_by_J[J]
            Pjumps = Pjumps_by_J[J]
            Qjumps = [ec_mul(db, Q, p) for _, db in coeffs]
            jp = [ec_add(pp, qq, p) for pp, qq in zip(Pjumps, Qjumps)]
            for keyname in KEYS:
                rec = run_walk(curve, J, coeffs, keyname, Q, ti, jp, start_cache)
                rec["true_n"] = n
                records[J][keyname].append(rec)

    summary = {}
    for J in J_LIST:
        cell = {}
        denom = math.sqrt(math.pi * r / 12.0)
        for keyname in KEYS:
            recs = records[J][keyname]
            adds = [rec["additions"] for rec in recs]
            rests = [rec["restarts"] for rec in recs]
            cens = sum(1 for rec in recs if rec["censored"])
            solved = sum(1 for rec in recs if rec["solved"])
            attempts = sum(rec["attempts"] for rec in recs)
            deg_restarts = sum(rec["restarts"] for rec in recs)
            trial_deg = sum(1 for rec in recs if rec["restarts"] > 0)
            inf_hits = sum(rec["infinity"] for rec in recs)
            same_hits = sum(rec["same_orbit"] for rec in recs)
            eb_hits = sum(rec["equal_b"] for rec in recs)
            step_hits = sum(rec["step_cap"] for rec in recs)
            deg_hits = same_hits + eb_hits + inf_hits
            cell[keyname] = {
                "targets": len(recs),
                "solved": solved,
                "censored": cens,
                "censored_rate": round(cens / len(recs), 6),
                "mean_additions": round(sum(adds) / len(adds), 6),
                "median_additions": round(quantile(adds, 0.5), 6),
                "mean_restarts": round(sum(rests) / len(rests), 6),
                "median_restarts": round(quantile(rests, 0.5), 6),
                "mean_additions_over_baseline": round(sum(adds) / len(adds) / denom, 6),
                "mean_additions_over_sqrt_r": round(sum(adds) / len(adds) / math.sqrt(r), 6),
                "degenerate_collisions": deg_hits,
                "degenerate_collision_rate_attempt": round(deg_hits / attempts, 6) if attempts else 0.0,
                "degenerate_collision_rate_trial": round(trial_deg / len(recs), 6),
                "mean_attempts": round(attempts / len(recs), 6),
                "restart_breakdown": {
                    "same_orbit": same_hits,
                    "equal_b_coeffs": eb_hits,
                    "infinity": inf_hits,
                    "step_cap": step_hits,
                },
                "verified_recoveries": solved,
            }
        # paired bootstrap for x_canon_high / hash_u mean total-work ratio
        a = [rec["additions"] for rec in records[J]["x_canon_high"]]
        b = [rec["additions"] for rec in records[J]["hash_u"]]
        ratio = (sum(a) / len(a)) / (sum(b) / len(b))
        lo, hi = paired_bootstrap_ratio(
            a, b, BOOTSTRAP_B,
            BOOTSTRAP_SEED + curve["bits"] * 100 + J)
        cell["paired_ratio_x_canon_high_over_hash_u"] = {
            "point": round(ratio, 6),
            "bootstrap_95_ci": [round(lo, 6), round(hi, 6)],
            "B": BOOTSTRAP_B,
        }
        summary[str(J)] = cell
    return summary, records


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    curves = {}
    census = {}
    walks = {}
    all_targets = {}

    for bits in BITS_LIST:
        curve = certify_curve(bits)
        curves[str(bits)] = curve
        census[str(bits)] = partition_census(curve)
        summary, records = run_walks(curve)
        walks[str(bits)] = summary
        # compact per-target additions for reproducibility/audit
        all_targets[str(bits)] = {
            str(J): {key: [rec["additions"] for rec in records[J][key]]
                     for key in KEYS}
            for J in J_LIST
        }

    # Evaluate pre-registered hypothesis clauses from the emitted numbers.
    part_a = True
    for bits in BITS_LIST:
        for J in J_LIST:
            c = census[str(bits)]["results"][str(J)]
            if not (0.50 * J <= c["x_canon_high"]["effective"] <= 0.62 * J):
                part_a = False
            if c["x_canon_high"]["tv"] < 0.32:
                part_a = False
            if c["u_mod"]["effective"] < 0.95 * J:
                part_a = False
            if c["hash_u"]["effective"] < 0.95 * J:
                part_a = False

    part_b = True
    for bits in BITS_LIST:
        for J in J_LIST:
            pr = walks[str(bits)][str(J)]["paired_ratio_x_canon_high_over_hash_u"]
            if pr["point"] < 1.15 or pr["bootstrap_95_ci"][0] <= 1.0:
                part_b = False

    out = {
        "ok": True,
        "task": "T-7423",
        "protocol": {
            "bits": list(BITS_LIST),
            "targets": TARGET_COUNTS,
            "J": list(J_LIST),
            "keys": list(KEYS),
            "census_samples_20_22": CENSUS_SAMPLES,
            "max_restarts": MAX_RESTARTS,
            "bootstrap_B": BOOTSTRAP_B,
            "hash_u": "SHA-256(8-byte big-endian u), first 8 digest bytes big-endian mod J",
            "canonical_rep": "min x among {x,beta*x,beta^2*x}, then min(y,p-y)",
            "jump_table": "J independent random scalar pairs (da,db) uniform in [1,r-1], shared across targets and keys",
            "baseline": "sqrt(pi*r/12)",
        },
        "curves": curves,
        "partition_census": census,
        "walks": walks,
        "hypothesis": {
            "part_a_partition": part_a,
            "part_b_work_penalty": part_b,
            "overall_supports": bool(part_a and part_b),
        },
        "no_sub_sqrt_claim": True,
        # compact arrays allow independent recomputation of every mean/median/CI
        "per_target_additions": all_targets,
    }
    # compact JSON on one line (small enough for verifier capture)
    sys.stdout.write(json.dumps(out, separators=(",", ":"), sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
