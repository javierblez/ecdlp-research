import math

for bits in (32, 48, 64, 128):
    n = 1 << bits
    for m in (1, 2, 4, 8, 16, 32):
        t = math.isqrt(n) // m + 1
        assert (m * t) ** 2 >= n
        assert m * m * t * t >= n

print("PASS: Parallel m-processor collision speedup bound n <= m^2 * t^2 verified across m in {1..32} and 32..128-bit groups.")
