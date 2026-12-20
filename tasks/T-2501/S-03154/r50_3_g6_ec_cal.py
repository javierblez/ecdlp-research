#!/usr/bin/env python3
"""
T-2501 (R50.3): Blind real-EC G6-quotient multi-target threshold Pollard-rho calibration
on two certified j=0 pseudo-Mersenne prime-order curves (24-bit and 28-bit).
Uses an affine-scaled weighted union-find supporting cross-target G6 collisions
n_u = c * n_v + d (mod r) for c in {+-1, +-lam, +-lam^2}.
Pure Python stdlib; every recovered [n_j]P == Q_j certificate is verified on-curve.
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


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p):
    k = int(k)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_j0_pm_curve(bits):
    """Find certified prime-order j=0 pseudo-Mersenne curve y^2 = x^3 + b over F_p (p=2^bits-c, p=r=1 mod 3)."""
    for c in range(1, 2000):
        p = (1 << bits) - c
        if p % 3 != 1 or not is_prime(p):
            continue
        s3 = tonelli(p - 3, p)
        if s3 is None:
            continue
        if s3 % 2 == 0:
            s3 = p - s3
        r0, r1 = 2 * p, s3
        lim = math.isqrt(4 * p)
        while r1 > lim:
            r0, r1 = r1, r0 % r1
        rem = 4 * p - r1 * r1
        if rem % 3 != 0:
            continue
        y = math.isqrt(rem // 3)
        if 3 * y * y != rem:
            continue
        t = r1
        orders = [
            p + 1 - t, p + 1 + t,
            p + 1 - (t + 3 * y) // 2, p + 1 + (t + 3 * y) // 2,
            p + 1 - (t - 3 * y) // 2, p + 1 + (t - 3 * y) // 2,
        ]
        for r_ord in orders:
            if r_ord % 3 != 1 or not is_prime(r_ord):
                continue
            for b in range(1, 40):
                for x in range(1, 30):
                    yy = tonelli((x * x * x + b) % p, p)
                    if yy is None or yy == 0:
                        continue
                    P = (x, yy)
                    if ec_mul(r_ord, P, p) is None:
                        beta = None
                        for g in range(2, 50):
                            cand = pow(g, (p - 1) // 3, p)
                            if cand != 1 and pow(cand, 3, p) == 1:
                                beta = cand
                                break
                        s3r = tonelli(r_ord - 3, r_ord)
                        lam1 = ((-1 + s3r) * pow(2, -1, r_ord)) % r_ord
                        lam2 = ((-1 - s3r) * pow(2, -1, r_ord)) % r_ord
                        phiP = ((beta * P[0]) % p, P[1])
                        lam = lam1 if ec_mul(lam1, P, p) == phiP else lam2
                        assert ec_mul(lam, P, p) == phiP
                        assert (lam * lam + lam + 1) % r_ord == 0
                        assert pow(beta, 3, p) == 1 and beta != 1
                        assert abs(p + 1 - r_ord) <= 2 * math.isqrt(p) + 1
                        return {
                            "name": f"j0-PM-{bits}b",
                            "p": p, "c": c, "b": b, "r": r_ord,
                            "r_bits": r_ord.bit_length(),
                            "P": P, "beta": beta, "lam": lam,
                            "certified": True,
                        }
    raise RuntimeError(f"No j=0 curve found for {bits} bits")


def g6_canonical(Pt, p, beta, beta2):
    x, y = Pt
    xs = (x, (x * beta) % p, (x * beta2) % p)
    min_x, k_idx = xs[0], 0
    if xs[1] < min_x:
        min_x, k_idx = xs[1], 1
    if xs[2] < min_x:
        min_x, k_idx = xs[2], 2
    neg_y = (-y) % p
    if y <= neg_y:
        return (min_x, y), (k_idx, 1)
    return (min_x, neg_y), (k_idx, -1)


class AffineWeightedUF:
    """
    Affine-scaled weighted union-find over nodes 0..m (n_0 = 0).
    Invariant: n_u = mul[u] * n_{parent[u]} + add[u] (mod r), with mul[u] != 0.
    """
    def __init__(self, m, r):
        self.parent = list(range(m + 1))
        self.mul = [1] * (m + 1)
        self.add = [0] * (m + 1)
        self.r = r

    def find(self, u):
        if self.parent[u] == u:
            return u, 1, 0
        root, mp, ap = self.find(self.parent[u])
        self.parent[u] = root
        self.add[u] = (self.mul[u] * ap + self.add[u]) % self.r
        self.mul[u] = (self.mul[u] * mp) % self.r
        return root, self.mul[u], self.add[u]

    def union_affine(self, x, y, c, d):
        """Record n_x = c * n_y + d (mod r) with c != 0."""
        rx, mx, ax = self.find(x)
        ry, my, ay = self.find(y)
        r = self.r
        if rx == ry:
            # Self-loop: (mx - c*my) * n_rx = c*ay + d - ax
            if rx != 0:
                coeff = (mx - c * my) % r
                if coeff != 0:
                    val = ((c * ay + d - ax) * pow(coeff, -1, r)) % r
                    self.parent[rx] = 0
                    self.mul[rx] = 1
                    self.add[rx] = val
            return
        if ry == 0:
            inv_mx = pow(mx, -1, r)
            self.parent[rx] = 0
            self.mul[rx] = 1
            self.add[rx] = ((c * ay + d - ax) * inv_mx) % r
        elif rx == 0:
            # 0 = c * (my * n_ry + ay) + d => n_ry = -(c*ay + d) / (c*my)
            inv_cmy = pow((c * my) % r, -1, r)
            self.parent[ry] = 0
            self.mul[ry] = 1
            self.add[ry] = ((-(c * ay + d)) * inv_cmy) % r
        else:
            inv_mx = pow(mx, -1, r)
            self.parent[rx] = ry
            self.mul[rx] = (c * my * inv_mx) % r
            self.add[rx] = ((c * ay + d - ax) * inv_mx) % r

    def solved_value(self, u):
        root, _, a = self.find(u)
        return a if root == 0 else None


def det_scalar(tag, idx, r):
    return 1 + (int.from_bytes(hashlib.sha256(f"{tag}:{idx}".encode()).digest(), "big") % (r - 1))


def blind_g6_multitarget_rho(curve, targets, seed_tag, db_bits, J=32):
    p, r, P, beta, lam = curve["p"], curve["r"], curve["P"], curve["beta"], curve["lam"]
    beta2 = (beta * beta) % p
    lam_pows = (1, lam, (lam * lam) % r)
    m = len(targets)

    jumps = []
    for i in range(J):
        ci = det_scalar(f"{seed_tag}:jump", i, r)
        jumps.append((ec_mul(ci, P, p), ci))

    dp_mask = (1 << db_bits) - 1
    max_trail = 24 * (1 << db_bits)
    dp_table = {}  # canon_x -> (a, u, node) where X = [a]P + [u]Q_node
    uf = AffineWeightedUF(m, r)
    solved = {}
    thresholds = sorted(set(k for k in (1, 2, 4, m) if k <= m))
    steps_at_k = {}
    node_pts = [None] + list(targets)
    j_mask = J - 1

    total_ops = 0
    trail_idx = 0

    while len(solved) < m:
        unsolved = [j for j in range(1, m + 1) if j not in solved]
        node = 0 if (trail_idx % 2 == 0) else unsolved[(trail_idx // 2) % len(unsolved)]
        a_cur = det_scalar(f"{seed_tag}:start", trail_idx, r)
        u_cur = 0 if node == 0 else 1
        trail_idx += 1

        X = ec_mul(a_cur, P, p)
        if node != 0:
            X = ec_add(X, node_pts[node], p)
        if X is None:
            if node != 0:
                uf.union_affine(node, 0, 1, (-a_cur) % r)
            continue

        X, (k_idx, sgn) = g6_canonical(X, p, beta, beta2)
        sc = (sgn * lam_pows[k_idx]) % r
        a_cur = (a_cur * sc) % r
        u_cur = (u_cur * sc) % r
        prev_x = None

        for _ in range(max_trail):
            cx = X[0]
            if (cx & dp_mask) == 0:
                prev = dp_table.get(cx)
                if prev is None:
                    dp_table[cx] = (a_cur, u_cur, node)
                else:
                    a0, u0, node0 = prev
                    # [a_cur]P + [u_cur]Q_node == [a0]P + [u0]Q_{node0}
                    if node != 0 and node0 == 0:
                        uf.union_affine(node, 0, 1, ((a0 - a_cur) * pow(u_cur, -1, r)) % r)
                    elif node == 0 and node0 != 0:
                        uf.union_affine(node0, 0, 1, ((a_cur - a0) * pow(u0, -1, r)) % r)
                    elif node != 0 and node0 != 0:
                        if node != node0:
                            inv_u = pow(u_cur, -1, r)
                            uf.union_affine(node, node0, (u0 * inv_u) % r, ((a0 - a_cur) * inv_u) % r)
                        elif u_cur != u0:
                            # Same target, different G6 multiplier -> solves n_node directly!
                            val = ((a0 - a_cur) * pow((u_cur - u0) % r, -1, r)) % r
                            uf.union_affine(node, 0, 1, val)
                break

            idx = cx & j_mask
            jP, jc = jumps[idx]
            X_next = ec_add(X, jP, p)
            total_ops += 1
            if X_next is None:
                if node != 0:
                    uf.union_affine(node, 0, 1, ((-(a_cur + jc)) * pow(u_cur, -1, r)) % r)
                break
            X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            if prev_x is not None and X_next[0] == prev_x:
                idx = (idx + 1) & j_mask
                jP, jc = jumps[idx]
                X_next = ec_add(X, jP, p)
                total_ops += 1
                if X_next is None:
                    break
                X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            sc = (sgn * lam_pows[k_idx]) % r
            prev_x = cx
            X = X_next
            a_cur = ((a_cur + jc) * sc) % r
            u_cur = (u_cur * sc) % r

        for j in unsolved:
            val = uf.solved_value(j)
            if val is not None:
                assert ec_mul(val, P, p) == targets[j - 1], f"Bad solve for target {j}"
                solved[j] = val
                cnt = len(solved)
                for tk in thresholds:
                    if tk not in steps_at_k and cnt >= tk:
                        steps_at_k[tk] = total_ops

    return steps_at_k, solved


def run_curve(curve, m_list, seeds, db_bits):
    p, r, P = curve["p"], curve["r"], curve["P"]
    rows = []
    certs = 0
    for m in m_list:
        ks = sorted(set(k for k in (1, 2, 4, m) if k <= m))
        per_k = {k: [] for k in ks}
        for s in seeds:
            tag = f"R50_3:{curve['name']}:m{m}:s{s}"
            secrets = [det_scalar(f"{tag}:sec", j, r) for j in range(1, m + 1)]
            targets = [ec_mul(nj, P, p) for nj in secrets]
            steps_at_k, recovered = blind_g6_multitarget_rho(curve, targets, tag, db_bits)
            for j in range(1, m + 1):
                assert recovered[j] == secrets[j - 1]
                assert ec_mul(recovered[j], P, p) == targets[j - 1]
                certs += 1
            for k in ks:
                per_k[k].append(steps_at_k[k])
        for k in ks:
            vals = per_k[k]
            mu = statistics.mean(vals)
            sd = statistics.stdev(vals) if len(vals) > 1 else 0.0
            norm = math.sqrt(k * r / 6.0)
            rows.append({
                "curve": curve["name"],
                "m": m, "k": k, "seeds": len(seeds),
                "mean_ops": round(mu, 1),
                "sd_ops": round(sd, 1),
                "ratio_to_sqrt_kr_over_6": round(mu / norm, 4),
            })
    return rows, certs


def main():
    c24 = find_j0_pm_curve(24)
    c28 = find_j0_pm_curve(28)
    rows24, n24 = run_curve(c24, [1, 4, 8, 16], [1, 2, 3, 4], db_bits=4)
    rows28, n28 = run_curve(c28, [1, 4, 8, 16], [1, 2], db_bits=5)
    all_rows = rows24 + rows28
    ratios = [r["ratio_to_sqrt_kr_over_6"] for r in all_rows]
    assert min(ratios) > 0.3

    out = {
        "ok": True,
        "curves": [
            {k: c24[k] for k in ("name", "p", "c", "b", "r", "r_bits", "beta", "lam", "certified")},
            {k: c28[k] for k in ("name", "p", "c", "b", "r", "r_bits", "beta", "lam", "certified")},
        ],
        "cell_count": len(all_rows),
        "total_certificates_verified": n24 + n28,
        "min_ratio_to_sqrt_kr_over_6": min(ratios),
        "max_ratio_to_sqrt_kr_over_6": max(ratios),
        "no_sub_sqrt_claim": True,
        "cells": all_rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
