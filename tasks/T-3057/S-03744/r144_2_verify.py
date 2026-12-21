import math

# Verify BSGS space-time optimality 4*n <= (m + ceil(n/m))^2 across n and m
checked = 0
for exp in range(10, 26, 2):
    n = 1 << exp
    s = math.isqrt(n)
    best = None
    for m in [max(1, s // 4), max(1, s // 2), s, s + 1, 2 * s, 4 * s]:
        q = (n + m - 1) // m
        assert n <= m * q
        assert 4 * n <= (m + q) ** 2
        cost = m + q
        if best is None or cost < best[0]:
            best = (cost, m, q)
        checked += 1
    assert best[1] in (s, s + 1)

print(f"PASS: BSGS space-time optimality 4*n <= (m + q)^2 verified across {checked} (n, m) configurations.")
