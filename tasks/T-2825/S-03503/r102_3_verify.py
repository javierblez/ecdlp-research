#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2825 (Mont-Ladder.3):
Constant-time Montgomery ladder vs binary double-and-add on 10 certified prime-order j=0 curves.
"""
import json
import random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def count_points_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def find_prime_order_j0_curves(n_curves=10):
    curves = []
    p = 1009
    while len(curves) < n_curves:
        if p % 6 == 1 and is_prime(p):
            for b in range(2, 30):
                order = count_points_j0(p, b)
                if is_prime(order) and order != p:
                    # Find generator
                    for x in range(1, p):
                        rhs = (x * x * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            # p = 1 mod 6, find sqrt via Tonelli-Shanks or pow if p=3 mod 4
                            y = None
                            if p % 4 == 3:
                                y = pow(rhs, (p + 1) // 4, p)
                            else:
                                # small p, brute force sqrt
                                for cand in range(1, p):
                                    if (cand * cand) % p == rhs:
                                        y = cand
                                        break
                            if y is not None and (y * y) % p == rhs:
                                curves.append((p, b, order, (x, y)))
                                break
                    break
        p += 6
    return curves


def binary_mul(k, P, p):
    R = None
    ops = 0
    for bit in bin(k)[2:]:
        R = ec_add(R, R, p)
        ops += 1
        if bit == "1":
            R = ec_add(R, P, p)
            ops += 1
    return R, ops


def montgomery_ladder(k, P, p, bit_len):
    R0 = None
    R1 = P
    ops = 0
    for i in range(bit_len - 1, -1, -1):
        bit = (k >> i) & 1
        if bit == 0:
            R1 = ec_add(R0, R1, p)
            R0 = ec_add(R0, R0, p)
        else:
            R0 = ec_add(R0, R1, p)
            R1 = ec_add(R1, R1, p)
        ops += 2
    return R0, ops


def main():
    rng = random.Random(2825)
    curves = find_prime_order_j0_curves(10)
    bit_len = 12
    mismatches = 0
    ladder_ops_set = set()
    binary_ops_list = []
    total_muls = 0

    for p, b, order, G in curves:
        for _ in range(25):
            k = rng.randrange(1 << (bit_len - 1), 1 << bit_len)
            P_bin, b_ops = binary_mul(k, G, p)
            P_lad, l_ops = montgomery_ladder(k, G, p, bit_len)
            if P_bin != P_lad:
                mismatches += 1
            ladder_ops_set.add(l_ops)
            binary_ops_list.append(b_ops)
            total_muls += 1

    assert mismatches == 0
    assert ladder_ops_set == {2 * bit_len}
    out = {
        "task": "T-2825",
        "curves_tested": len(curves),
        "total_scalar_muls": total_muls,
        "bit_length": bit_len,
        "mismatches": mismatches,
        "ladder_ops_unique": sorted(ladder_ops_set),
        "ladder_ops_variance": 0.0,
        "binary_ops_min": min(binary_ops_list),
        "binary_ops_max": max(binary_ops_list),
        "binary_ops_mean": round(sum(binary_ops_list) / len(binary_ops_list), 2),
        "all_passed": True,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
