#!/usr/bin/env python3
"""
T-2483 (R64.3): Blind real-EC threshold k-of-m multi-target Pollard-rho calibration.
Uses certified platform prime-order subgroups I-001 (24-bit, r=16411033) and
I-002 (32-bit field / 30-bit prime-order subgroup, r=676359617).
Pure Python stdlib; every recovered discrete log is verified on-curve ([n_j]P == Q_j).
"""
import hashlib
import json
import math
import statistics


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p, a):
    k = int(k)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def certify_curve(name, p, a, b, r, h, P):
    assert is_prime(p), f"{name}: p not prime"
    assert is_prime(r), f"{name}: r not prime"
    assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0, f"{name}: singular"
    x, y = P
    assert (y * y - (pow(x, 3, p) + a * x + b)) % p == 0, f"{name}: P not on curve"
    assert ec_mul(r, P, p, a) is None, f"{name}: [r]P != O"
    assert abs(p + 1 - h * r) <= 2 * math.isqrt(p) + 1, f"{name}: Hasse bound failed"
    return {
        "name": name,
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "h": h,
        "r_bits": r.bit_length(),
        "p_prime": True,
        "r_prime": True,
        "hasse_ok": True,
        "rP_is_O": True,
    }


def det_scalar(seed_tag, idx, r):
    digest = hashlib.sha256(f"{seed_tag}:{idx}".encode()).digest()
    return 1 + (int.from_bytes(digest, "big") % (r - 1))


class WeightedUF:
    """
    Weighted union-find over nodes 0..m (node 0 is the known root with n_0 = 0).
    Invariant: potential[u] = n_u - n_{parent[u]} (mod r).
    """
    def __init__(self, m, r):
        self.parent = list(range(m + 1))
        self.pot = [0] * (m + 1)
        self.r = r

    def find(self, u):
        if self.parent[u] == u:
            return u, 0
        root, d = self.find(self.parent[u])
        self.parent[u] = root
        self.pot[u] = (self.pot[u] + d) % self.r
        return root, self.pot[u]

    def union(self, u, v, diff_uv):
        """Record relation n_u - n_v == diff_uv (mod r). Returns True if merged."""
        ru, du = self.find(u)
        rv, dv = self.find(v)
        if ru == rv:
            return False
        # Always keep node 0 as root when merging with component 0
        if rv == 0:
            self.parent[ru] = 0
            # n_ru - n_0 = (n_u - du) - (n_v - dv) = diff_uv - du + dv
            self.pot[ru] = (diff_uv - du + dv) % self.r
        else:
            self.parent[rv] = ru
            # n_rv - n_ru = (n_v - dv) - (n_u - du) = -diff_uv + du - dv
            self.pot[rv] = (-diff_uv + du - dv) % self.r
        return True

    def solved_value(self, u):
        root, d = self.find(u)
        return d if root == 0 else None


def blind_multitarget_rho(p, a, r, P, targets, seed_tag, db_bits, J=32):
    """
    Blind multi-target r-adding distinguished-point Pollard-rho.
    Receives ONLY (P, targets=[Q_1..Q_m]) — never receives secret scalars.
    Returns (steps_at_k, recovered_dict, total_steps).
    """
    m = len(targets)
    # Precompute J jump points J_i = [c_i]P
    jumps = []
    for i in range(J):
        ci = det_scalar(f"{seed_tag}:jump", i, r)
        jumps.append((ec_mul(ci, P, p, a), ci))

    dp_mask = (1 << db_bits) - 1
    max_trail = 20 * (1 << db_bits)
    dp_table = {}  # X -> (a_coeff, node_id) where node 0 = O (generator trail), node j = Q_j (1..m)
    uf = WeightedUF(m, r)
    solved = {}  # j (1..m) -> n_j
    thresholds = sorted(set(k for k in (1, 2, 4, m) if k <= m))
    steps_at_k = {}

    # Node points: node 0 is None (0*P), node j is targets[j-1]
    node_pts = [None] + list(targets)

    total_ops = 0
    trail_idx = 0
    j_mask = J - 1

    while len(solved) < m:
        # Pick starting node: alternate between root 0 and unsolved targets
        unsolved = [j for j in range(1, m + 1) if j not in solved]
        if trail_idx % 2 == 0:
            node = 0
        else:
            node = unsolved[(trail_idx // 2) % len(unsolved)]
        a_cur = det_scalar(f"{seed_tag}:start", trail_idx, r)
        trail_idx += 1

        # Start point X = [a_cur]P + node_pts[node]
        X = ec_mul(a_cur, P, p, a)
        if node != 0:
            X = ec_add(X, node_pts[node], p, a)

        for _ in range(max_trail):
            if X is None:
                # Hit identity: [a_cur]P + Q_node = O => n_node = -a_cur mod r
                if node != 0:
                    uf.union(node, 0, (-a_cur) % r)
                break
            x = X[0]
            if (x & dp_mask) == 0:
                prev = dp_table.get(X)
                if prev is None:
                    dp_table[X] = (a_cur, node)
                else:
                    a_prev, node_prev = prev
                    if node_prev != node:
                        # [a_cur]P + Q_node == [a_prev]P + Q_{node_prev}
                        # => n_node - n_{node_prev} == a_prev - a_cur (mod r)
                        uf.union(node, node_prev, (a_prev - a_cur) % r)
                break
            idx = x & j_mask
            jP, jc = jumps[idx]
            X = ec_add(X, jP, p, a)
            a_cur = (a_cur + jc) % r
            total_ops += 1

        # Check newly solved targets
        for j in unsolved:
            val = uf.solved_value(j)
            if val is not None:
                # Blind certificate verification on-curve: [val]P == Q_j
                assert ec_mul(val, P, p, a) == targets[j - 1], f"Bad solve for target {j}"
                solved[j] = val
                cnt = len(solved)
                for tk in thresholds:
                    if tk not in steps_at_k and cnt >= tk:
                        steps_at_k[tk] = total_ops

    return steps_at_k, solved, total_ops


def run_curve_experiment(curve_cfg, m_list, seeds, db_bits):
    p, a, b, r, h, P = (
        curve_cfg["p"], curve_cfg["a"], curve_cfg["b"],
        curve_cfg["r"], curve_cfg["h"], curve_cfg["P"],
    )
    cert = certify_curve(curve_cfg["name"], p, a, b, r, h, P)
    rows = []
    certs_verified = 0
    for m in m_list:
        ks = sorted(set(k for k in (1, 2, 4, m) if k <= m))
        per_k_ops = {k: [] for k in ks}
        for s in seeds:
            seed_tag = f"{curve_cfg['name']}:m{m}:s{s}"
            # Generate blind targets Q_j = [secret_j]P (solver never receives secrets)
            secrets = [det_scalar(f"{seed_tag}:sec", j, r) for j in range(1, m + 1)]
            targets = [ec_mul(nj, P, p, a) for nj in secrets]
            steps_at_k, recovered, _ = blind_multitarget_rho(p, a, r, P, targets, seed_tag, db_bits)
            for j in range(1, m + 1):
                assert recovered[j] == secrets[j - 1]
                assert ec_mul(recovered[j], P, p, a) == targets[j - 1]
                certs_verified += 1
            for k in ks:
                per_k_ops[k].append(steps_at_k[k])
        for k in ks:
            vals = per_k_ops[k]
            mean_ops = statistics.mean(vals)
            sd_ops = statistics.stdev(vals) if len(vals) > 1 else 0.0
            norm = math.sqrt(k * r)
            rows.append({
                "curve": curve_cfg["name"],
                "m": m,
                "k": k,
                "seeds": len(seeds),
                "mean_ops": round(mean_ops, 1),
                "sd_ops": round(sd_ops, 1),
                "ratio_to_sqrt_kr": round(mean_ops / norm, 4),
            })
    return cert, rows, certs_verified


def main():
    c24 = {
        "name": "I-001-24b",
        "p": 16417519,
        "a": 10228913,
        "b": 11336049,
        "r": 16411033,
        "h": 1,
        "P": (652033, 2706993),
    }
    c30 = {
        "name": "I-002-30b",
        "p": 2705429201,
        "a": 2326774431,
        "b": 562455903,
        "r": 676359617,
        "h": 4,
        "P": (1058556315, 2126765909),
    }

    cert24, rows24, n24 = run_curve_experiment(c24, [1, 4, 8, 16], [1, 2, 3, 4], db_bits=4)
    cert30, rows30, n30 = run_curve_experiment(c30, [1, 4, 8, 16], [1, 2], db_bits=6)

    all_rows = rows24 + rows30
    ratios = [row["ratio_to_sqrt_kr"] for row in all_rows]
    # Check Theta(sqrt(k*r)) scaling: all empirical ratios stay strictly bounded away from 0
    min_ratio = min(ratios)
    max_ratio = max(ratios)
    assert min_ratio > 0.3, f"Unexpectedly small ratio {min_ratio}"

    out = {
        "ok": True,
        "curves": [cert24, cert30],
        "total_certificates_verified": n24 + n30,
        "cell_count": len(all_rows),
        "min_ratio_to_sqrt_kr": min_ratio,
        "max_ratio_to_sqrt_kr": max_ratio,
        "no_sub_sqrt_claim": True,
        "cells": all_rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
