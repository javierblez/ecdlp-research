import json
import math

ORDERS = (10007, 10009, 10037, 10039)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def main():
    report = {}
    for n in ORDERS:
        assert is_prime(n)
        best = None
        for a in range(1, n + 1):
            b = -(-n // a)
            assert a * b >= n
            assert 4 * (a * b) <= (a + b) ** 2
            assert (a + b) ** 2 >= 4 * n
            cost = a + b
            if best is None or cost < best[0]:
                best = (cost, a, b)
        cost, a, b = best
        m = math.isqrt(n - 1) + 1
        assert cost >= 2 * math.sqrt(n)
        assert cost <= 2 * m
        assert a + -(-n // a) == cost
        report[str(n)] = {"min_baby_plus_giant": cost, "two_sqrt_n": round(2 * math.sqrt(n), 3), "m": m, "a": a, "b": b}
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "orders": len(ORDERS), "per_order": report, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
