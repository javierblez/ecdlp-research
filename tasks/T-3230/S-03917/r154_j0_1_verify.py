import math

# Real BW6-761 parameters (El Housni-Guillevic 2020, 2-chain over BLS12-377)
p = 0x01ae3a4617c510eac63b05c06ca1493b1a22d9f300f5138f1ef3622fba094800170b5d44300000008508c00000000001
# Wait: that is BLS12-377 p, which IS the subgroup order r of BW6-761!
r_bw6 = p
p_bw6 = 0x122e824fb83ce0ad187c94004faff3eb926186a81d14688528275ef8087be41707ba638e584e91903cebaff25b423048689c8ed12f9fd9071dcd3dc73ebff2e98a116c25667a8f8160cf8aeeaf0a437e6913e6870000082f49d00000000008b
easy = (p_bw6**3 - 1) * (p_bw6 + 1)
phi6 = p_bw6**2 - p_bw6 + 1
assert easy * phi6 == p_bw6**6 - 1
assert phi6 % r_bw6 == 0
assert math.gcd(easy, r_bw6) == 1

print("PASS: Real 761-bit BW6-761 k=6 cyclotomic factorization (p^3-1)(p+1)(p^2-p+1) = p^6-1 & r | Phi_6(p) verified.")
