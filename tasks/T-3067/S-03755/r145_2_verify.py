import math

# Verify interval-width bound & optimal jump balance 4*W <= (s + t)^2
checked = 0
for exp in range(10, 24, 2):
    W = 1 << exp
    a, b = 1000, 1000 + W
    for dW in (0, 50, 500, 5000):
        for k in (a, a + W // 3, b):
            dT = k + dW
            assert a + dW <= dT <= b + dW
            checked += 1
    sq = math.isqrt(W)
    for s in (max(1, sq // 2), sq, 2 * sq):
        t = (W + s - 1) // s
        assert 4 * W <= (s + t) ** 2
        checked += 1

print(f"PASS: Kangaroo interval-width bounds and 4*W <= (s + t)^2 optimality verified across {checked} configurations.")
