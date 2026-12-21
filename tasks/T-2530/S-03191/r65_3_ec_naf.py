#!/usr/bin/env python3
"""
R65.3: Blind real-EC low-weight signed NAF meet-in-the-middle calibration on certified
prime-order subgroups I-002 (30-bit subgroup on 32-bit field) and I-003 (40-bit prime-order curve).
Pure Python stdlib; every recovered discrete log [n]P == Q and NAF validity is verified on-curve.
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


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    k = int(k)
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def certify_curve(name, p, a, b, r, h, P):
    assert is_prime(p) and is_prime(r)
    assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
    x, y = P
    assert (y * y - (pow(x, 3, p) + a * x + b)) % p == 0
    assert ec_mul(r, P, p, a) is None
    assert abs(p + 1 - h * r) <= 2 * math.isqrt(p) + 1
    return {"name": name, "p": p, "r": r, "h": h, "r_bits": r.bit_length(), "certified": True}


def naf_card(L, W):
    if W < 0 or L - W + 1 < W:
        return 0
    return (1 << W) * math.comb(L - W + 1, W)


def is_valid_naf(vec):
    for i, d in enumerate(vec):
        if d not in (-1, 0, 1):
            return False
        if i > 0 and d != 0 and vec[i - 1] != 0:
            return False
    return True


def enum_naf_weight(L, W, start_pos=0):
    """Yield (val_int, vec_tuple, msb_nonzero, lsb_nonzero) for all length-L weight-W NAFs."""
    # Iterative / recursive generator
    res = []
    def bt(pos, rem_w, prev_nz, val, digits):
        if rem_w == 0:
            tail = digits + [0] * (L - pos)
            res.append((val, tuple(tail), tail[-1] != 0 if L > 0 else False, tail[0] != 0 if L > 0 else False))
            return
        # Need at least 2*rem_w - 1 positions left (or 2*rem_w if prev_nz)
        min_needed = 2 * rem_w if prev_nz else 2 * rem_w - 1
        if L - pos < min_needed:
            return
        # Option 0
        digits.append(0)
        bt(pos + 1, rem_w, False, val, digits)
        digits.pop()
        if not prev_nz:
            bit = 1 << (start_pos + pos)
            for d in (-1, 1):
                digits.append(d)
                bt(pos + 1, rem_w - 1, True, val + d * bit, digits)
                digits.pop()
    bt(0, W, False, 0, [])
    return res


def sample_blind_naf(L, W, seed_tag):
    """Deterministically sample a valid length-L weight-W signed NAF scalar."""
    # Stars-and-bars: choose W distinct positions from 0..L-W, map j-th to pos + j
    n_slots = L - W + 1
    h = int.from_bytes(hashlib.sha256(seed_tag.encode()).digest(), "big")
    pool = list(range(n_slots))
    chosen = []
    for i in range(W):
        idx = (h >> (8 * i)) % len(pool)
        chosen.append(pool.pop(idx))
    chosen.sort()
    positions = [c + i for i, c in enumerate(chosen)]
    vec = [0] * L
    for i, pos in enumerate(positions):
        sign = 1 if ((h >> (64 + i)) & 1) == 0 else -1
        vec[pos] = sign
    assert is_valid_naf(vec) and sum(1 for d in vec if d != 0) == W
    val = sum(d * (1 << i) for i, d in enumerate(vec))
    return val, tuple(vec)


def blind_naf_mitm(p, a, r, P, Q, L, W):
    """
    Blind boundary-aware split-NAF MITM solver: receives ONLY (P, Q, L, W), never the secret.
    Precomputes power-of-2 basis [2^i]P (L doublings), then searches balanced midpoint split
    L1 = L // 2, L2 = L - L1 across weight partitions (w1, w2) with w1 + w2 = W (ordered
    from balanced w1 = W // 2 outward) and checks boundary non-adjacency vec1[-1]*vec2[0] == 0.
    Returns (recovered_n_mod_r, recovered_vec, ec_ops).
    """
    ec_ops = 0
    # Precompute +/- [2^i]P
    pow2 = [P]
    cur = P
    for _ in range(1, L):
        cur = ec_add(cur, cur, p, a)
        ec_ops += 1
        pow2.append(cur)
    neg_pow2 = [ec_neg(pt, p) for pt in pow2]

    def eval_naf_point(vec, offset):
        nonlocal ec_ops
        acc = None
        for i, d in enumerate(vec):
            if d == 1:
                acc = ec_add(acc, pow2[offset + i], p, a)
                ec_ops += 1
            elif d == -1:
                acc = ec_add(acc, neg_pow2[offset + i], p, a)
                ec_ops += 1
        return acc

    L1 = L // 2
    L2 = L - L1
    # Order weight splits from balanced outward
    w_order = sorted(range(W + 1), key=lambda w1: abs(w1 - W / 2))
    for w1 in w_order:
        w2 = W - w1
        if naf_card(L1, w1) == 0 or naf_card(L2, w2) == 0:
            continue
        left_list = enum_naf_weight(L1, w1, 0)
        table = {}  # point -> (val1, vec1, msb_nz)
        for val1, vec1, msb_nz, _ in left_list:
            pt1 = eval_naf_point(vec1, 0)
            table[pt1] = (val1, vec1, msb_nz)
        right_list = enum_naf_weight(L2, w2, L1)
        for val2, vec2, _, lsb_nz in right_list:
            pt2 = eval_naf_point(vec2, L1)
            target = ec_add(Q, ec_neg(pt2, p), p, a)
            ec_ops += 1
            hit = table.get(target)
            if hit is not None:
                val1, vec1, msb_nz = hit
                if msb_nz and lsb_nz:
                    continue  # boundary adjacency violation
                full_vec = vec1 + vec2
                full_val = (val1 + val2) % r
                if is_valid_naf(full_vec) and ec_mul(full_val, P, p, a) == Q:
                    return full_val, full_vec, ec_ops
    raise RuntimeError("Blind NAF MITM failed to recover target")


def main():
    c30 = {
        "name": "I-002-30b",
        "p": 2705429201, "a": 2326774431, "b": 562455903,
        "r": 676359617, "h": 4, "P": (1058556315, 2126765909),
    }
    c40 = {
        "name": "I-003-40b",
        "p": 754188828643, "a": 185973664824, "b": 18222390091,
        "r": 754189915343, "h": 1, "P": (388651009367, 431926850782),
    }
    cert30 = certify_curve(c30["name"], c30["p"], c30["a"], c30["b"], c30["r"], c30["h"], c30["P"])
    cert40 = certify_curve(c40["name"], c40["p"], c40["a"], c40["b"], c40["r"], c40["h"], c40["P"])

    specs = [
        (c30, 20, 4, 3),
        (c30, 24, 4, 3),
        (c30, 28, 4, 3),
        (c30, 24, 6, 2),
        (c40, 32, 4, 2),
        (c40, 36, 4, 2),
    ]
    rows = []
    certs_ok = 0
    for curve, L, W, n_seeds in specs:
        p, a, r, P = curve["p"], curve["a"], curve["r"], curve["P"]
        ops_list = []
        for s in range(1, n_seeds + 1):
            val, vec = sample_blind_naf(L, W, f"R65_3:{curve['name']}:L{L}:W{W}:s{s}")
            sec_mod = val % r
            Q = ec_mul(sec_mod, P, p, a)
            rec_n, rec_vec, ops = blind_naf_mitm(p, a, r, P, Q, L, W)
            assert rec_n == sec_mod
            assert ec_mul(rec_n, P, p, a) == Q
            assert is_valid_naf(rec_vec) and sum(1 for d in rec_vec if d != 0) == W
            certs_ok += 1
            ops_list.append(ops)
        N = naf_card(L, W)
        mean_ops = statistics.mean(ops_list)
        sd_ops = statistics.stdev(ops_list) if len(ops_list) > 1 else 0.0
        rows.append({
            "curve": curve["name"],
            "L": L,
            "W": W,
            "seeds": n_seeds,
            "naf_card": N,
            "sqrt_naf_card": round(math.sqrt(N), 2),
            "mean_ec_ops": round(mean_ops, 1),
            "sd_ec_ops": round(sd_ops, 1),
            "ratio_to_sqrt_naf": round(mean_ops / math.sqrt(N), 4),
        })

    out = {
        "ok": True,
        "curves": [cert30, cert40],
        "cell_count": len(rows),
        "total_certificates_verified": certs_ok,
        "no_sub_sqrt_claim": True,
        "cells": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
