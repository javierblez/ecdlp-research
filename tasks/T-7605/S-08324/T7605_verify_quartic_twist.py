#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7605 quartic-twist Legendre bias identity."""
import bisect
import json
import math


def is_prime(n: int) -> bool:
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


def qr_table(p: int) -> bytearray:
    qr = bytearray(p)
    for y in range(1, (p + 1) // 2 + 1):
        qr[(y * y) % p] = 1
    return qr


def chi_val(a: int, p: int, qr: bytearray) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if qr[a] else -1


def curve_count_sum(a: int, b: int, p: int, qr: bytearray):
    """Return (#E, S_chi) with S_chi over all affine points aggregated by x."""
    n = 1  # point at infinity
    s = 0
    for x in range(p):
        fx = (x * x % p * x + a * x + b) % p
        c = 0 if fx == 0 else (1 if qr[fx] else -1)
        n += 1 + c
        if x:
            sx = 1 if qr[x] else -1
            s += sx * (1 + c)
    return n, s


def formula_sum(a: int, b: int, p: int, qr: bytearray) -> int:
    total = 0
    for x in range(p):
        fx = (x * x % p * x + a * x + b) % p
        total += chi_val(x * fx, p, qr)
    return total


def find_curves():
    primes = [n for n in range(1 << 11, 1 << 14) if is_prime(n)]
    j0 = []
    gen = []
    # deterministic scan of primes and b values
    for p in primes:
        qr = qr_table(p)
        if p % 3 == 1 and len(j0) < 100:
            for b in range(1, 25):
                if (27 * b * b) % p == 0:
                    continue
                n, s = curve_count_sum(0, b, p, qr)
                if is_prime(n):
                    twist_n, _ = curve_count_sum(0, (b * b) % p, p, qr)
                    j0.append((p, 0, b, n, s, twist_n))
                    break
        if len(gen) < 100:
            for b in range(1, 25):
                if b == 0 or (4 * (-3) ** 3 + 27 * b * b) % p == 0:
                    continue
                n, s = curve_count_sum(-3 % p, b, p, qr)
                if is_prime(n):
                    gen.append((p, -3 % p, b, n, s, None))
                    break
        if len(j0) == 100 and len(gen) == 100:
            break
    return j0, gen


def ks_distance(xs, ys):
    xs = sorted(xs)
    ys = sorted(ys)
    vals = sorted(set(xs + ys))
    best = 0.0
    nx = len(xs)
    ny = len(ys)
    for v in vals:
        cx = bisect.bisect_right(xs, v) / nx
        cy = bisect.bisect_right(ys, v) / ny
        d = abs(cx - cy)
        if d > best:
            best = d
    return best


def variance(vals):
    mean = sum(vals) / len(vals)
    return sum((v - mean) ** 2 for v in vals) / len(vals)


def main():
    j0, gen = find_curves()
    violations = 0
    eq_direct_formula = 0
    eq_twist = 0
    hasse_ok = 0
    both_prime = 0
    bit_ok = 0
    cm_biases = []
    gen_biases = []
    max_bias_norm = 0.0

    for p, a, b, n, s, twist_n in j0:
        qr = qr_table(p)
        formula = formula_sum(a, b, p, qr)
        if s == formula:
            eq_direct_formula += 1
        else:
            violations += 1
        t_twist = p + 1 - twist_n
        if s == -t_twist - 1:
            eq_twist += 1
        else:
            violations += 1
        if is_prime(n) and is_prime(p):
            both_prime += 1
        if 12 <= p.bit_length() <= 14:
            bit_ok += 1
        if (s + 1) ** 2 <= 4 * p:
            hasse_ok += 1
        else:
            violations += 1
        bias = (s + 1) / math.sqrt(p)
        cm_biases.append(bias)
        max_bias_norm = max(max_bias_norm, abs(bias))

    for p, a, b, n, s, _ in gen:
        qr = qr_table(p)
        formula = formula_sum(a, b, p, qr)
        if s == formula:
            eq_direct_formula += 1
        else:
            violations += 1
        # j != 0, 1728 and nonsingular
        if a % p != 0 and b % p != 0 and (4 * a * a * a + 27 * b * b) % p != 0:
            pass
        else:
            violations += 1
        if is_prime(n) and is_prime(p):
            both_prime += 1
        if 12 <= p.bit_length() <= 14:
            bit_ok += 1
        if (s + 1) ** 2 <= 4 * p:
            hasse_ok += 1
        else:
            violations += 1
        bias = (s + 1) / math.sqrt(p)
        gen_biases.append(bias)
        max_bias_norm = max(max_bias_norm, abs(bias))

    ks = ks_distance(cm_biases, gen_biases)
    var_cm = variance(cm_biases)
    var_gen = variance(gen_biases)
    out = {
        "ok": violations == 0 and len(j0) == 100 and len(gen) == 100,
        "violations": violations,
        "j0_curves": len(j0),
        "general_curves": len(gen),
        "prime_orders_curves": both_prime,
        "bit_length_ok_curves": bit_ok,
        "direct_vs_formula_matches": eq_direct_formula,
        "j0_twist_identity_matches": eq_twist,
        "hasse_bound_matches": hasse_ok,
        "max_abs_normalized_bias": round(max_bias_norm, 6),
        "ks_distance_cm_vs_general": round(ks, 6),
        "variance_cm": round(var_cm, 6),
        "variance_general": round(var_gen, 6),
        "variance_ratio_cm_over_general": round(var_cm / var_gen, 6),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
