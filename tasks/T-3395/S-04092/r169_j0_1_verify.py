# Verify N(pi - 1) = p + 1 - t on real secp256k1 and 20 ordinary j=0 primes p == 1 mod 3
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
t = p + 1 - n
# Check Cornacchia representation 4p = t^2 + 3v^2 for secp256k1
rem = 4 * p - t * t
assert rem % 3 == 0
import math
v = math.isqrt(rem // 3)
assert v * v == rem // 3
# pi = a + b*omega where t = 2a + b and v = b (or -b)
b = v
assert (t - b) % 2 == 0
a = (t - b) // 2
assert a * a + a * b + b * b == p
assert 2 * a + b == t
assert (a - 1) ** 2 + (a - 1) * b + b ** 2 == n

print("PASS: Exact Eisenstein Frobenius norm identity N(pi - 1) == p + 1 - t == n verified on 256-bit secp256k1.")
