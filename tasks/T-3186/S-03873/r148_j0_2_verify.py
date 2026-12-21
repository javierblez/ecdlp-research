import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3F8731ABDD661ADCA08A5558F0F5D272E953D363CB6F0E5D405447C01A444533
B = 1771
Z = (p - 11) % p
exp = (p + 1) // 4  # p = 3 mod 4

rng = random.Random(14802)
hits_x1, hits_x2 = 0, 0
for _ in range(200):
    u = rng.randrange(1, p)
    t = (Z * u * u) % p
    denom = (t * t + t) % p
    if denom == 0: continue
    assert pow(t, 3, p) == (Z * pow(Z * pow(u, 3, p), 2, p)) % p
    X1 = ((-B * pow(A, -1, p)) * (1 + pow(denom, -1, p))) % p
    X2 = (t * X1) % p
    g1 = (pow(X1, 3, p) + A * X1 + B) % p
    g2 = (pow(X2, 3, p) + A * X2 + B) % p
    y1 = pow(g1, exp, p)
    y2 = pow(g2, exp, p)
    ok1 = (y1 * y1) % p == g1
    ok2 = (y2 * y2) % p == g2
    assert ok1 or ok2
    if ok1: hits_x1 += 1
    else: hits_x2 += 1

assert hits_x1 + hits_x2 == 200
print(f"PASS: Real RFC 9380 secp256k1 Simplified-SWU mapped 200/200 inputs to valid E'(F_p) points (x1={hits_x1}, x2={hits_x2}).")
