import math

curves = [
    ("BLS12-381",
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001),
    ("BN254",
     0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47,
     0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001),
]

for name, p, r in curves:
    easy = (p**6 - 1) * (p**2 + 1)
    phi12 = p**4 - p**2 + 1
    assert easy * phi12 == p**12 - 1
    assert phi12 % r == 0
    assert math.gcd(easy, r) == 1

print("PASS: Exact (p^6-1)(p^2+1)(p^4-p^2+1) = p^12-1 & r | Phi_12(p) verified on real BLS12-381 and BN254.")
