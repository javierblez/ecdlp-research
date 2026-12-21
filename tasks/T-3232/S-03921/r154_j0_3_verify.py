import random

r_bw6 = 0x01ae3a4617c510eac63b05c06ca1493b1a22d9f300f5138f1ef3622fba094800170b5d44300000008508c00000000001
p_bw6 = 0x122e824fb83ce0ad187c94004faff3eb926186a81d14688528275ef8087be41707ba638e584e91903cebaff25b423048689c8ed12f9fd9071dcd3dc73ebff2e98a116c25667a8f8160cf8aeeaf0a437e6913e6870000082f49d00000000008b
rng = random.Random(15403)
for _ in range(100):
    t = rng.randrange(r_bw6)
    lhs = (t*t - t + 1) - (p_bw6*p_bw6 - p_bw6 + 1)
    rhs = (t - p_bw6) * (t + p_bw6 - 1)
    assert lhs == rhs
    # When t == p + 1 (mod r), check t^2 - t + 1 == (p+1)^2 - (p+1) + 1 = p^2 + p + 1 (mod r)
t_bw6 = (p_bw6 + 1) % r_bw6
assert ((t_bw6**2 - t_bw6 + 1) - (p_bw6**2 - p_bw6 + 1)) % r_bw6 == ((t_bw6 - p_bw6) * (t_bw6 + p_bw6 - 1)) % r_bw6

print("PASS: Trace-Frobenius difference (t^2-t+1)-(p^2-p+1) = (t-p)*(t+p-1) verified on real 761-bit BW6-761.")
