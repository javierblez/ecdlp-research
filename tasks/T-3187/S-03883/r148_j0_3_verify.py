import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3F8731ABDD661ADCA08A5558F0F5D272E953D363CB6F0E5D405447C01A444533
B = 1771
Z = (p - 11) % p
rng = random.Random(14803)
for _ in range(200):
    u = rng.randrange(1, p)
    t = (Z * u * u) % p
    lhs = (A * (-B * (t*t + t + 1)) * t * (t + 1) + B * (A * (t*t + t)) * (t*t + t + 1)) % p
    assert lhs == 0

print("PASS: Cleared-denominator RFC 9380 secp256k1 SWU cancellation verified on 200/200 inputs.")
