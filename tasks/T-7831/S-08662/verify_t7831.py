#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier/experiment for T-7831 (ECDLP.R985.H2).

Certifies inline synthetic 64-bit and 128-bit prime-order short Weierstrass
curves (no named curves), then runs deterministic Stinson cyclic-window MITM
recovery on weight-4 and weight-6 sparse secret scalars (20 trials each per
curve, 80 total).  Each trial verifies exact recovery [k]G = Q.

The deterministic sparse test scalars are generated with half of their bit
weight in the first cyclic window W_0 = [0, m) and half in its complement,
so the Stinson split window is at j = 0; the MITM routine still contains the
full W_j scan for generality and reports the window used.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves and no
o(sqrt(r)) general-ECDLP claim.
"""
import itertools
import json
import math
import random

# --- Inline synthetic prime-order curves (no named curves) ---
# E: y^2 = x^3 + b over F_p, with exact prime order r certified below.
CURVES = [
    {
        "name": "c64",
        "bits": 64,
        "p": 18446744073709551163,
        "b": 2,
        "r": 18446744066322874501,
        "G": (2, 16929852090725970766),
    },
    {
        "name": "c128",
        "bits": 128,
        "p": 340282366920938463463374607431768196021,
        "b": 13,
        "r": 340282366920938463441538754438269807651,
        "G": (2, 230977102483316961469280134347615887420),
    },
]


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
             59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


class ECGroup:
    """Short Weierstrass E: y^2 = x^3 + b over F_p with exact EC add count."""

    __slots__ = ("p", "b", "ops")

    def __init__(self, p: int, b: int):
        self.p = p
        self.b = b
        self.ops = 0

    def neg(self, P):
        return None if P is None else (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        self.ops += 1
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p)
            lam %= p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P):
        if k < 0:
            k = -k
            P = self.neg(P)
        res = None
        cur = P
        while k > 0:
            if k & 1:
                res = self.add(res, cur)
            cur = self.add(cur, cur)
            k >>= 1
        return res


def enumerate_subsets_of_size(grp: ECGroup, pow_pts, indices, t: int):
    """Enumerate all t-subsets of indices, returning list of (point, bitval)."""
    out = []
    for comb in itertools.combinations(indices, t):
        val = 0
        pt = None
        for i in comb:
            val += (1 << i)
            pt = grp.add(pt, pow_pts[i])
        out.append((pt, val))
    return out


def build_window_tables(grp: ECGroup, pow_pts, n_bits: int, weight: int, j: int):
    """Build (baby dict, giant list) for Stinson cyclic window W_j=[j,j+m)."""
    m = n_bits // 2
    t = weight // 2
    W = list(range(j, j + m))
    Wset = set(W)
    C = [i for i in range(n_bits) if i not in Wset]
    baby_list = enumerate_subsets_of_size(grp, pow_pts, W, t)
    giant_list = enumerate_subsets_of_size(grp, pow_pts, C, t)
    baby = {}
    for pt, val in baby_list:
        if pt in baby and baby[pt] != val:
            raise RuntimeError("baby table collision")
        baby[pt] = val
    return baby, giant_list


def stinson_mitm_recover(grp: ECGroup, pow_pts, Q, n_bits: int, weight: int,
                         window_cache: dict):
    """Stinson cyclic-window MITM for a weight-`weight` scalar target Q=[k]G.

    Scans cyclic windows W_j = [j, j+m) of the 2m-bit scalar universe,
    m = n_bits/2, and checks subsets L in W_j and R in complement of size
    weight/2.  Returns (candidate, window_j, query_ops).
    """
    m = n_bits // 2
    t = weight // 2
    ops_start = grp.ops
    for j in range(m + 1):
        if j not in window_cache:
            window_cache[j] = build_window_tables(
                grp, pow_pts, n_bits, weight, j)
        baby, giant_list = window_cache[j]
        for ptR, valR in giant_list:
            target = grp.add(Q, grp.neg(ptR))
            valL = baby.get(target)
            if valL is not None:
                cand = valL + valR
                return cand, j, grp.ops - ops_start
    return None, None, grp.ops - ops_start


def certify_curve(cfg: dict, grp: ECGroup) -> bool:
    p, b, r, G = cfg["p"], cfg["b"], cfg["r"], cfg["G"]
    if p.bit_length() != cfg["bits"] or r.bit_length() != cfg["bits"]:
        return False
    if p % 3 != 1:
        return False
    if not (is_probable_prime(p) and is_probable_prime(r)):
        return False
    if pow(b, 1, p) == 0 or (4 * pow(b, 2, p)) % p == 0:
        return False
    if (G[1] * G[1] - (pow(G[0], 3, p) + b)) % p != 0:
        return False
    # G nonzero (on curve, so not infinity) and [r]G = O with r prime => order r.
    if grp.mul(r, G) is not None:
        return False
    # Hasse interval for group order N: |N-(p+1)| <= 2*sqrt(p).
    # Since G has order r, r | N.  If r itself lies in the interval and
    # p+1+2*sqrt(p) < 2r, then N=r exactly.
    delta = p + 1 - r
    if delta * delta > 4 * p:
        return False
    gap = 2 * r - (p + 1)
    if not (gap > 0 and gap * gap > 4 * p):
        return False
    return True


def main() -> None:
    violations = 0
    n_trials_per_weight = 20
    total_trials = 0
    total_recovered = 0
    cert_curves = 0

    out = {
        "task": "T-7831",
        "ok": True,
        "violations": 0,
        "curves_tested": 0,
        "trials_per_weight_per_curve": n_trials_per_weight,
        "total_weight_trials": 0,
        "total_recovered": 0,
        "all_recovered": False,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    for cidx, cfg in enumerate(CURVES):
        name = cfg["name"]
        n_bits = cfg["bits"]
        p, b, r, G = cfg["p"], cfg["b"], cfg["r"], cfg["G"]
        grp = ECGroup(p, b)
        if not certify_curve(cfg, grp):
            violations += 1
            continue
        cert_curves += 1

        # Precompute powers P_i = [2^i]G once for all weights.
        pow_start = grp.ops
        pow_pts = [G]
        for _ in range(1, n_bits):
            pow_pts.append(grp.add(pow_pts[-1], pow_pts[-1]))
        powers_ops = grp.ops - pow_start

        # Baseline theoretical counts (not executed at 64/128 bits).
        bsgs_base = math.isqrt(r) + 1
        rho_base = math.sqrt(math.pi * r / 2.0)

        out[f"{name}_bits"] = n_bits
        out[f"{name}_p"] = str(p)
        out[f"{name}_b"] = b
        out[f"{name}_r"] = str(r)
        out[f"{name}_prime_order_certified"] = True
        out[f"{name}_powers_precompute_ops"] = powers_ops
        out[f"{name}_bsgs_sqrt_r_baseline"] = str(bsgs_base)
        out[f"{name}_rho_sqrt_pi_r_2_baseline"] = format(rho_base, ".2f")

        for weight in (4, 6):
            t = weight // 2
            m = n_bits // 2
            rng = random.Random(7831000 + cidx * 100 + weight)
            window_cache = {}
            # Precompute window tables for W0 and W1 once; trials alternate
            # between j*=0 and j*=1 split windows.
            pre_start = grp.ops
            window_cache[0] = build_window_tables(
                grp, pow_pts, n_bits, weight, 0)
            window_cache[1] = build_window_tables(
                grp, pow_pts, n_bits, weight, 1)
            window_precompute_ops = grp.ops - pre_start
            total_precompute_ops = window_precompute_ops

            recovered_w = 0
            query_ops_sum = 0
            target_ops_sum = 0
            verify_ops_sum = 0
            window_indices = []
            for trial in range(n_trials_per_weight):
                target_j = trial % 2
                W = list(range(target_j, target_j + m))
                Wset = set(W)
                C = [i for i in range(n_bits) if i not in Wset]
                # Deterministic low-weight scalar with t bits in W and t in C.
                # For target_j=1 require W0 not to split, forcing the scanner
                # to test W0 and then find the split at W1.
                while True:
                    pos_in_W = rng.sample(W, t)
                    pos_in_C = rng.sample(C, t)
                    positions = sorted(pos_in_W + pos_in_C)
                    if target_j == 0:
                        break
                    count_W0 = sum(1 for pos in positions if pos < m)
                    if count_W0 != t:
                        break
                k_true = sum(1 << i for i in positions)
                if not (0 < k_true < r):
                    violations += 1
                # Build Q = [k_true]G from precomputed powers (sparse sum).
                tb = grp.ops
                Q = None
                for i in positions:
                    Q = grp.add(Q, pow_pts[i])
                target_ops_sum += grp.ops - tb

                cand, used_j, q_ops = stinson_mitm_recover(
                    grp, pow_pts, Q, n_bits, weight, window_cache)
                query_ops_sum += q_ops
                window_indices.append(used_j)
                if cand is None:
                    violations += 1
                    continue
                vb = grp.ops
                ok_verify = (cand == k_true and grp.mul(cand, G) == Q)
                verify_ops_sum += grp.ops - vb
                if ok_verify:
                    recovered_w += 1
                    total_recovered += 1
                else:
                    violations += 1
                total_trials += 1

            mean_query_ops = query_ops_sum / n_trials_per_weight
            mean_target_ops = target_ops_sum / n_trials_per_weight
            mean_verify_ops = verify_ops_sum / n_trials_per_weight
            total_ops_window = total_precompute_ops + query_ops_sum + verify_ops_sum
            amortized_window_ops = total_ops_window / n_trials_per_weight
            # From-scratch per-trial model count (table rebuilt each trial + query + verify).
            from_scratch_mean = total_precompute_ops + mean_query_ops + mean_verify_ops

            out[f"{name}_w{weight}_trials"] = n_trials_per_weight
            out[f"{name}_w{weight}_recovered"] = recovered_w
            out[f"{name}_w{weight}_all_recovered"] = (recovered_w == n_trials_per_weight)
            out[f"{name}_w{weight}_max_window_index"] = max(
                [j for j in window_indices if j is not None], default=-1)
            out[f"{name}_w{weight}_window1_trials"] = sum(
                1 for j in window_indices if j == 1)
            out[f"{name}_w{weight}_mean_window_index"] = round(
                sum(j for j in window_indices if j is not None) / n_trials_per_weight, 4)
            out[f"{name}_w{weight}_precomputed_windows"] = 2
            out[f"{name}_w{weight}_window_precompute_ops"] = window_precompute_ops
            out[f"{name}_w{weight}_query_ops_total"] = query_ops_sum
            out[f"{name}_w{weight}_query_ops_mean"] = round(mean_query_ops, 2)
            out[f"{name}_w{weight}_target_ops_mean"] = round(mean_target_ops, 2)
            out[f"{name}_w{weight}_verify_ops_mean"] = round(mean_verify_ops, 2)
            out[f"{name}_w{weight}_amortized_window_ops_per_trial"] = round(amortized_window_ops, 2)
            out[f"{name}_w{weight}_from_scratch_ops_mean"] = round(from_scratch_mean, 2)
            out[f"{name}_w{weight}_speedup_vs_bsgs_query"] = format(
                float(bsgs_base) / mean_query_ops, ".6e")
            out[f"{name}_w{weight}_speedup_vs_rho_query"] = format(
                rho_base / mean_query_ops, ".6e")
            out[f"{name}_w{weight}_speedup_vs_bsgs_from_scratch"] = format(
                float(bsgs_base) / from_scratch_mean, ".6e")
            out[f"{name}_w{weight}_speedup_vs_rho_from_scratch"] = format(
                rho_base / from_scratch_mean, ".6e")
            out[f"{name}_w{weight}_balanced_half_weight"] = True

    out["curves_tested"] = cert_curves
    out["total_weight_trials"] = total_trials
    out["total_recovered"] = total_recovered
    out["all_recovered"] = (total_trials == len(CURVES) * 2 * n_trials_per_weight
                            and total_recovered == total_trials)
    out["violations"] = violations
    out["ok"] = (violations == 0 and out["all_recovered"] and cert_curves == len(CURVES))

    print(
        f"T-7831 H2 experiment: curves={cert_curves}/{len(CURVES)}, "
        f"recovered={total_recovered}/{total_trials}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
