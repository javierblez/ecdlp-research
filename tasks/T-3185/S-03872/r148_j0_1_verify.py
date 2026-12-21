import random

# Real RFC 9380 secp256k1 3-isogenous curve E': y^2 = x^3 + A'*x + B' over F_p
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3F8731ABDD661ADCA08A5558F0F5D272E953D363CB6F0E5D405447C01A444533
B = 1771
Z = (p - 11) % p  # RFC 9380 non-square Z = -11
assert pow(Z, (p - 1) // 2, p) == p - 1

rng = random.Random(14801)
checked = 0
for _ in range(250):
    u = rng.randrange(1, p)
    t = (Z * u * u) % p
    denom = (t * t + t) % p
    if denom == 0: continue
    X1 = ((-B * pow(A, -1, p)) * (1 + pow(denom, -1, p))) % p
    X2 = (t * X1) % p
    g1 = (pow(X1, 3, p) + A * X1 + B) % p
    g2 = (pow(X2, 3, p) + A * X2 + B) % p
    assert (A * X1 * t * (t + 1) + B * (t * t + t + 1)) % p == 0
    assert g2 == (pow(t, 3, p) * g1) % p
    checked += 1
    if checked == 200: break

assert checked == 200
print("PASS: Real RFC 9380 secp256k1 Simplified-SWU cubic ratio g(X2) = t^3 * g(X1) verified on 200/200 inputs.")
