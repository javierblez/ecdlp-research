import json
import math

P256 = 2 ** 256 - 2 ** 32 - 977
N256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def tv(p, t):
    d = 4 * p - t * t
    assert d >= 0 and d % 3 == 0
    v = math.isqrt(d // 3)
    assert 3 * v * v == d
    return v


def check(p, t):
    v = tv(p, t)
    assert 4 * p == t * t + 3 * v * v
    assert 16 * p == (-t + 3 * v) ** 2 + 3 * (t + v) ** 2
    assert 16 * p == (-t - 3 * v) ** 2 + 3 * (t - v) ** 2
    return v


def main():
    assert P256 % 3 == 1
    t = P256 + 1 - N256
    check(P256, t)
    primes = []
    cases = 0
    for p in range(7, 100000):
        if p % 3 == 1 and is_prime(p):
            for t in range(-2 * math.isqrt(p) - 1, 2 * math.isqrt(p) + 2):
                d = 4 * p - t * t
                if d >= 0 and d % 3 == 0 and 3 * math.isqrt(d // 3) ** 2 == d:
                    check(p, t)
                    cases += 1
                    if p not in primes:
                        primes.append(p)
                    break
        if len(primes) == 15:
            break
    assert len(primes) == 15
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "secp256k1_ok": True, "primes_checked": len(primes), "largest_prime": max(primes), "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
