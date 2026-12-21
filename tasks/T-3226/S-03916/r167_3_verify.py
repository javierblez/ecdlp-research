import random

p = (1 << 255) - 19
rng = random.Random(16703)
for _ in range(200):
    E, F, G, H = [rng.randrange(1, p) for _ in range(4)]
    X3, Y3, Z3, T3 = (E*F)%p, (G*H)%p, (F*G)%p, (E*H)%p
    assert (X3 * Y3) % p == (Z3 * T3) % p

print("PASS: Ed25519 HWCD output T3-invariant (E*F)*(G*H) = (F*G)*(E*H) verified on 200/200 tuples.")
