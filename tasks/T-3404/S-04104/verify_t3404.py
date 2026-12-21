import json
import math

P = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def emul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u - y * v)


def trace(z):
    return 2 * z[0] - z[1]


def norm(z):
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def main():
    assert P % 3 == 1
    t = P + 1 - N
    d = 4 * P - t * t
    assert d % 3 == 0
    v = math.isqrt(d // 3)
    assert 3 * v * v == d and (t + v) % 2 == 0
    pi = ((t + v) // 2, v)
    assert trace(pi) == t and norm(pi) == P
    w = (0, 1)
    zetas = [(1, 0), (0, 1), (-1, -1)]
    zetas = zetas + [(-a, -b) for a, b in zetas]
    traces = []
    for z in zetas:
        assert norm(z) == 1
        twisted = emul(z, pi)
        assert norm(twisted) == P
        traces.append(trace(twisted))
    assert len(set(traces)) == 6
    expected = {t, -t, (-t + 3 * v) // 2, -(-t + 3 * v) // 2, (-t - 3 * v) // 2, -(-t - 3 * v) // 2}
    assert (-t + 3 * v) % 2 == 0 and (-t - 3 * v) % 2 == 0
    assert set(traces) == expected
    assert sum(traces) == 0
    assert 2 * t + (-t + 3 * v) + (-t - 3 * v) == 0
    assert (2 * t) ** 2 + (-t + 3 * v) ** 2 + (-t - 3 * v) ** 2 == 6 * (t * t + 3 * v * v) == 24 * P
    assert sum(x * x for x in traces) == 12 * P
    orders = []
    bound = 2 * math.isqrt(P) + 2
    for tr in traces:
        assert abs(tr) <= bound
        dd = 4 * P - tr * tr
        assert dd % 3 == 0 and 3 * math.isqrt(dd // 3) ** 2 == dd
        orders.append(P + 1 - tr)
    assert N in orders and len(set(orders)) == 6
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "twists": 6, "traces_sum_zero": True, "sum_sq_traces_eq_12p": True, "actual_order_among_twists": True, "p_bits": P.bit_length(), "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
