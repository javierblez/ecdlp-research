r_bw6 = 0x01ae3a4617c510eac63b05c06ca1493b1a22d9f300f5138f1ef3622fba094800170b5d44300000008508c00000000001
p_bw6 = 0x122e824fb83ce0ad187c94004faff3eb926186a81d14688528275ef8087be41707ba638e584e91903cebaff25b423048689c8ed12f9fd9071dcd3dc73ebff2e98a116c25667a8f8160cf8aeeaf0a437e6913e6870000082f49d00000000008b

m, rem = divmod(p_bw6**2 - p_bw6 + 1, r_bw6)
assert rem == 0
assert p_bw6**3 + 1 == (p_bw6 + 1) * m * r_bw6
assert p_bw6**6 - 1 == (p_bw6**3 - 1) * (p_bw6 + 1) * m * r_bw6
assert (p_bw6**3 + 1) % r_bw6 == 0
assert (p_bw6**2 - 1) % r_bw6 != 0 and (p_bw6**3 - 1) % r_bw6 != 0

print("PASS: Real 761-bit BW6-761 exact embedding degree k=6 (r | p^3+1, r !| p^2-1, r !| p^3-1) verified.")
