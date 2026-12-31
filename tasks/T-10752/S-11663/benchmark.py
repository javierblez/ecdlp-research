#!/usr/bin/env python3
"""Deterministic pure-Python multi-target and synthetic-target ECDLP benchmark.

For prime-order short-Weierstrass curves over F_p with p in
{10007, 65537, 262147}, this script finds a certified prime-order curve by
exact O(p) Legendre point counting, certifies the subgroup order by scalar
multiplication, and runs:
  (i) multi-target BSGS for M in {1, 4, 16, 64};
  (ii) single-target BSGS baseline (M = 1);
  (iii) randomized synthetic-target batching Q_i = Q + [u_i] P.
All discrete logarithms are checked exactly. The final stdout line is JSON.
"""
import json
import math

MASK64 = (1 << 64) - 1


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


def ceil_sqrt(n):
    x = math.isqrt(n)
    return x if x * x == n else x + 1


def ceil_div(a, b):
    return (a + b - 1) // b


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        raise ValueError("non-residue")
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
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
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


class Curve:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a
        self.b = b

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def sub(self, P, Q):
        return self.add(P, self.neg(Q))

    def mul(self, k, P):
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R


def find_prime_order_curve(p, a=1):
    """Deterministically find a cyclic prime-order curve E/F_p with fixed a."""
    sq = bytearray(p)
    for x in range(1, (p + 1) // 2):
        sq[(x * x) % p] = 1
    for b in range(1, 2000):
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        char_sum = 0
        for x in range(p):
            x2 = x * x % p
            rhs = (x2 * x + a * x + b) % p
            if rhs != 0:
                char_sum += 1 if sq[rhs] else -1
        order = p + 1 + char_sum
        if order != p and is_prime(order):
            curve = Curve(p, a, b)
            for x in range(p):
                x2 = x * x % p
                rhs = (x2 * x + a * x + b) % p
                if rhs != 0 and sq[rhs]:
                    y = mod_sqrt(rhs, p)
                    P = (x, y)
                    if curve.mul(order, P) is None:
                        return curve, P, order
    raise RuntimeError("no prime-order curve found")


def bsgs_multi(curve, P, targets, r, B, G):
    """Multi-target BSGS with B baby steps and G giant steps per target."""
    if B > r:
        raise ValueError("baby table exceeds subgroup order")
    table = {}
    cur = None
    for j in range(B):
        table[cur] = j
        cur = curve.add(cur, P)
    step = cur  # step = [B] P
    baby_ops = B  # B-1 table additions plus the [B]P giant step
    logs = []
    giant_ops = 0
    for Q in targets:
        gamma = Q
        found = None
        for k in range(G):
            j = table.get(gamma, -1)
            if j != -1:
                found = (k * B + j) % r
                break
            if k != G - 1:
                gamma = curve.sub(gamma, step)
                giant_ops += 1
        if found is None:
            raise RuntimeError("BSGS failed to recover target")
        if curve.mul(found, P) != Q:
            raise RuntimeError("BSGS certificate mismatch")
        logs.append(found)
    return logs, baby_ops + giant_ops, baby_ops, giant_ops


def lcg_stream(seed, count, modulus):
    state = seed & MASK64
    out = []
    for _ in range(count):
        state = (state * 6364136223846793005 + 1442695040888963407) & MASK64
        out.append(state % modulus)
    return out


def main():
    primes = [10007, 65537, 262147]
    M_values = [1, 4, 16, 64]
    curves_report = []
    all_ok = True
    total_recoveries = 0

    for p in primes:
        curve, P, r = find_prime_order_curve(p, a=1)
        assert curve.mul(r, P) is None
        sqrt_r = math.sqrt(r)
        single_table = {}
        multi_rows = []
        synthetic_rows = []

        # (ii) explicit single-target BSGS baseline M = 1.
        n_single = (7 * r) // 11 + 1
        Q_single = curve.mul(n_single, P)
        B1 = ceil_sqrt(r)
        G1 = ceil_div(r, B1)
        logs1, actual1, baby1, giant1 = bsgs_multi(
            curve, P, [Q_single], r, B1, G1)
        assert logs1 == [n_single]
        total_recoveries += 1
        W_single = B1 + G1
        assert W_single * W_single >= 4 * r
        single_table = {
            "B": B1,
            "G": G1,
            "recovered_n": logs1[0],
            "exact_recovery": True,
            "scheduled_ops": W_single,
            "actual_group_ops": actual1,
            "ratio_to_2sqrt_r": round(W_single / (2.0 * sqrt_r), 6),
        }

        # (i) multi-target BSGS for M in {1, 4, 16, 64}.
        for M in M_values:
            seed = (0x9E3779B97F4A7C15 ^ (p * 1000003) ^ (M * 0x517CC1B727220A95)) & MASK64
            ns = [(v % (r - 1)) + 1 for v in lcg_stream(seed, M, r - 1)]
            targets = [curve.mul(n, P) for n in ns]
            B = ceil_sqrt(M * r)
            G = ceil_div(r, B)
            logs, actual, baby, giant = bsgs_multi(
                curve, P, targets, r, B, G)
            assert logs == ns
            total_recoveries += M
            W_batch = B + M * G
            W_avg = ceil_div(W_batch, M)
            # Nearest-integer average per target also satisfies the floor.
            assert W_batch * W_batch >= 4 * M * r
            assert W_batch * W_batch >= r
            assert M * W_avg * W_avg >= 4 * r
            assert M * W_avg >= W_batch
            if M == 1:
                assert W_batch * W_batch >= 4 * r
                assert W_avg * W_avg >= r
            ratio_batch = W_batch / (2.0 * math.sqrt(M * r))
            ratio_avg = W_avg / (2.0 * math.sqrt(r / M))
            assert 1.0 <= ratio_batch < 1.25, (p, M, ratio_batch)
            assert 1.0 <= ratio_avg < 1.35, (p, M, ratio_avg)
            multi_rows.append({
                "M": M,
                "B": B,
                "G": G,
                "all_logs_exact": True,
                "W_batch_scheduled": W_batch,
                "W_batch_actual_group_ops": actual,
                "W_avg": W_avg,
                "W_batch_sq_ge_4Mr": W_batch * W_batch >= 4 * M * r,
                "M_W_avg_sq_ge_4r": M * W_avg * W_avg >= 4 * r,
                "ratio_W_batch_to_2sqrt_Mr": round(ratio_batch, 6),
                "ratio_W_avg_to_2sqrt_r_over_M": round(ratio_avg, 6),
                "baby_ops": baby,
                "giant_ops": giant,
            })

        # (iii) synthetic-target randomized batching Q_i = Q + [u_i] P.
        n0 = (r // 3 + 17) % r
        if n0 == 0:
            n0 = 1
        Q0 = curve.mul(n0, P)
        for M in M_values:
            seed = (0xD1B54A32D192ED03 ^ (p * 999983) ^ (M * 0x94D049BB133111EB)) & MASK64
            u = lcg_stream(seed, M, r)
            synth_targets = [curve.add(Q0, curve.mul(ui, P)) for ui in u]
            B = ceil_sqrt(M * r)
            G = ceil_div(r, B)
            logs, actual, baby, giant = bsgs_multi(
                curve, P, synth_targets, r, B, G)
            recovered = [(logs[i] - u[i]) % r for i in range(M)]
            assert all(v == n0 for v in recovered)
            assert all(curve.mul(v, P) == Q0 for v in recovered)
            total_recoveries += M
            W_search = B + M * G
            W_syn = M + W_search
            assert W_syn * W_syn >= r
            assert W_syn * W_syn * W_syn >= 3 * r
            assert (M + W_search) * (M + W_search) >= r
            assert M * W_search * W_search >= r
            synthetic_rows.append({
                "M": M,
                "B": B,
                "G": G,
                "all_targets_exact": True,
                "W_search_scheduled": W_search,
                "W_search_actual_group_ops": actual,
                "W_syn": W_syn,
                "ratio_W_syn_to_sqrt_r": round(W_syn / sqrt_r, 6),
                "W_syn_sq_ge_r": True,
                "W_syn_cube_ge_3r": True,
                "joint_pair_floor_holds": True,
                "independent_floor_holds": True,
            })

        curves_report.append({
            "p": p,
            "a": curve.a,
            "b": curve.b,
            "r": r,
            "P": [P[0], P[1]],
            "rP_is_infinity": curve.mul(r, P) is None,
            "single_target_bsgs": single_table,
            "multi_target_bsgs": multi_rows,
            "synthetic_target_batching": synthetic_rows,
        })

    out = {
        "ok": True,
        "seed_policy": "fixed deterministic 64-bit LCG streams",
        "curves_tested": len(primes),
        "prime_orders_certified": all(c["rP_is_infinity"] for c in curves_report),
        "M_values": M_values,
        "total_exact_discrete_log_recoveries": total_recoveries,
        "all_recoveries_exact": all_ok,
        "curves": curves_report,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
