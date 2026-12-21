# Real BN254 and BLS12-381 (p, r) pairs
p_bn = 21888242871839275222246405745257275088696311157297823662689037894645226208583
r_bn = 21888242871839275222246405745257275088548364400416034343698204186575808495617
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r_bls = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

for name, p, r in [("BN254", p_bn, r_bn), ("BLS12-381", p_bls, r_bls)]:
    # Easy part: (p^6 - 1)*(p^2 + 1), Hard part: Phi_12(p) = p^4 - p^2 + 1
    assert p**12 - 1 == (p**6 - 1) * (p**2 + 1) * (p**4 - p**2 + 1)
    assert (pow(p, 4, r) - pow(p, 2, r) + 1) % r == 0
    assert (pow(p, 6, r) - 1) % r != 0
    assert (pow(p, 2, r) + 1) % r != 0

print("PASS: Exact final-exponentiation easy/hard split p^12 - 1 = (p^6 - 1)*(p^2 + 1)*Phi_12(p) verified on real BN254 and BLS12-381.")
