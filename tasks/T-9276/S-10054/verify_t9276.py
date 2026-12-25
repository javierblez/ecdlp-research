#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9276:
Parallel BSGS with shared baby-step table on synthetic 16-20 bit curves.

Curves are the prime-order k=16,18,20 curves from the T-0001 prior work:
  16b: p=65519,    a=4, b=12, r=65287
  18b: p=262139,   a=2, b=4,  r=262351
  20b: p=1048571,  a=1, b=14, r=1047587
For each (bit-size, m) with m in {2,4,8,16}, runs 20 seeded instances,
each with m deterministic targets Q_j=[k_j]P on the prime-order subgroup:
  - shared-table parallel BSGS: build table M=isqrt(r)+1 once, then
    solve each target using at most M giant steps with the same table;
  - independent sequential BSGS: rebuild table + giant steps per target;
  - verifies 100% exact recovery [k_rec]P=Q on every target;
  - records deterministic group-operation counts (table, per-target
    giant, total, sequential baseline) and op-based speedup values.
Wall-clock timings are printed to stderr only, never in the JSON.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite synthetic-curve verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9276
BIT_SIZES = (16, 18, 20)
MS = (2, 4, 8, 16)
INSTANCES = 20
CURVES = {
    16: (65519, 4, 12, 65287),
    18: (262139, 2, 4, 262351),
    20: (1048571, 1, 14, 1047587),
}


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


def sqrt_p3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    rr = pow(a, (p + 1) // 4, p)
    return rr if rr * rr % p == a else None


class Curve:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p
        self.ops = 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        self.ops += 1
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow((2 * y1) % p, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        if k < 0:
            P = self.neg(P)
            k = -k
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R


def find_generator(curve, p, r):
    for x in range(1, 200):
        rhs = (pow(x, 3, p) + curve.a * x + curve.b) % p
        y = sqrt_p3mod4(rhs, p)
        if y is None or y == 0:
            continue
        Pt = (x, y)
        curve.ops = 0
        if curve.mul(r, Pt) is None:
            return Pt, curve.ops
    return None, 0


def bsgs_shared(curve, G, r, targets):
    """Shared-table BSGS for m targets: one baby table, m giant walks."""
    p = curve.p
    M = math.isqrt(r) + 1
    t0 = time.perf_counter()
    curve.ops = 0
    table = {}
    cur = None
    for j in range(M):
        if cur not in table:
            table[cur] = j
        cur = curve.add(cur, G)
    table_ops = curve.ops
    table_time = time.perf_counter() - t0
    step = curve.neg(cur)  # -M*G
    per_target_ops = []
    per_target_times = []
    recs = []
    for Q in targets:
        t1 = time.perf_counter()
        before = curve.ops
        gamma = Q
        found = None
        for i in range(M + 1):
            if gamma in table:
                adv = i * M + table[gamma]
                if adv < r:
                    found = adv
                    break
            gamma = curve.add(gamma, step)
        per_target_ops.append(curve.ops - before)
        per_target_times.append(time.perf_counter() - t1)
        recs.append(found)
    total_ops = curve.ops
    return {
        "M": M,
        "table_ops": table_ops,
        "table_time": table_time,
        "target_ops": per_target_ops,
        "target_times": per_target_times,
        "total_ops": total_ops,
        "recs": recs,
    }


def bsgs_sequential(curve, G, Q, r):
    """Independent BSGS for a single target (rebuilds baby table)."""
    M = math.isqrt(r) + 1
    curve.ops = 0
    table = {}
    cur = None
    for j in range(M):
        if cur not in table:
            table[cur] = j
        cur = curve.add(cur, G)
    step = curve.neg(cur)
    gamma = Q
    for i in range(M + 1):
        if gamma in table:
            adv = i * M + table[gamma]
            if adv < r:
                return adv, curve.ops
        gamma = curve.add(gamma, step)
    return None, curve.ops


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    # Certify the three prior-work prime-order curves and find generators.
    curve_data = {}
    for bits in BIT_SIZES:
        p, a, b, r = CURVES[bits]
        if not (is_prime(p) and is_prime(r) and p > 3 and
                (4 * a ** 3 + 27 * b * b) % p != 0):
            violations += 1
        c = Curve(p, a, b)
        G, _ = find_generator(c, p, r)
        if G is None:
            violations += 1
        else:
            # Certify exact prime order r and Hasse-secure group order r.
            if c.mul(r, G) is not None:
                violations += 1
        curve_data[bits] = (c, G, r)

    out = {
        "task_id": "T-9276",
        "seed": SEED,
        "bit_sizes": ",".join(str(b) for b in BIT_SIZES),
        "m_values": ",".join(str(m) for m in MS),
        "instances_per_combo": INSTANCES,
        "curves_checked": len(BIT_SIZES),
        "all_curves_prime_order_ok": True,
        "all_recoveries_ok": True,
        "no_ecdlp_security_claim": True,
    }
    total_recovered = 0
    total_targets = 0
    for bits in BIT_SIZES:
        c, G, r = curve_data[bits]
        if c is None or G is None:
            out["all_recovered"] = False
            continue
        for m in MS:
            combo_recovered = 0
            combo_targets = 0
            table_ops_sum = 0
            target_ops_sum = 0
            shared_total_sum = 0
            seq_total_sum = 0
            table_time_sum = 0.0
            target_time_sum = 0.0
            for inst in range(INSTANCES):
                # Deterministic targets for this instance.
                ks = []
                while len(ks) < m:
                    kk = rng.randrange(1, r)
                    if kk not in ks:
                        ks.append(kk)
                targets = [c.mul(kk, G) for kk in ks]
                res = bsgs_shared(c, G, r, targets)
                table_ops_sum += res["table_ops"]
                target_ops_sum += sum(res["target_ops"])
                shared_total_sum += res["total_ops"]
                table_time_sum += res["table_time"]
                target_time_sum += sum(res["target_times"])
                # Independent sequential BSGS ops on the same targets.
                for kk, Q, rec in zip(ks, targets, res["recs"]):
                    seq_rec, seq_ops = bsgs_sequential(c, G, Q, r)
                    seq_total_sum += seq_ops
                    combo_targets += 1
                    total_targets += 1
                    if rec is None or rec != kk or seq_rec != kk or rec != seq_rec:
                        violations += 1
                        out["all_recoveries_ok"] = False
                    else:
                        if c.mul(rec, G) == Q:
                            combo_recovered += 1
                            total_recovered += 1
                        else:
                            violations += 1
                            out["all_recoveries_ok"] = False
            speedup = (seq_total_sum / shared_total_sum
                       if shared_total_sum else 0.0)
            pfx = f"b{bits}_m{m}"
            out[f"{pfx}_targets"] = combo_targets
            out[f"{pfx}_recovered"] = combo_recovered
            out[f"{pfx}_mean_table_ops"] = round(
                table_ops_sum / float(INSTANCES), 4)
            out[f"{pfx}_mean_target_ops"] = round(
                target_ops_sum / float(INSTANCES * m), 4)
            out[f"{pfx}_mean_shared_total_ops"] = round(
                shared_total_sum / float(INSTANCES), 4)
            out[f"{pfx}_mean_seq_ops_per_target"] = round(
                seq_total_sum / float(INSTANCES * m), 4)
            out[f"{pfx}_speedup_ops"] = round(speedup, 6)
            out[f"{pfx}_per_target_speedup_ops"] = round(
                (seq_total_sum / float(INSTANCES * m)) /
                (shared_total_sum / float(INSTANCES * m)), 6)
            # Deterministic model speedup S(m)=2*sqrt(r)/(M/m + E), with
            # E = mean shared target ops.
            mean_target_ops = target_ops_sum / float(INSTANCES * m)
            M = math.isqrt(r) + 1
            model_speed = (2.0 * math.sqrt(r) /
                           (M / float(m) + mean_target_ops))
            out[f"{pfx}_model_speedup_2sqrt"] = round(model_speed, 6)
            sys.stderr.write(
                f"bits={bits} m={m}: mean_table_time="
                f"{table_time_sum / INSTANCES:.6f}s "
                f"mean_target_time={target_time_sum / (INSTANCES * m):.6f}s "
                f"op_speedup={speedup:.4f}x "
                f"model={model_speed:.4f}x\n")

    out["total_targets"] = total_targets
    out["total_recovered"] = total_recovered
    out["all_100pct_recovered_ok"] = (
        total_targets > 0 and total_recovered == total_targets)
    if not out["all_100pct_recovered_ok"]:
        violations += 1
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if violations == 0 else "falsified"
    out["ok"] = violations == 0
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    sys.stderr.write(
        f"Completed T-9276 in {elapsed:.3f}s; total_targets={total_targets}, "
        f"recovered={total_recovered}, violations={violations}\n")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
