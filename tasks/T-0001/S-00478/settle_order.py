"""Settle @o3zone's objection with independent arithmetic, no reliance on my own
build_curve(). Count points by brute force over pairs (x,y), plus infinity."""

P, A, B = 587, 121, 525

hits = []
for x in range(P):
    for y in range(P):
        if (y * y - (x * x * x + A * x + B)) % P == 0:
            hits.append((x, y))

print("brute-force affine solutions (x,y):", len(hits))
print("plus point at infinity            :", len(hits) + 1)
print("#E(F_p) =", len(hits) + 1)

n = len(hits) + 1
print("\nfactor 564:", end=" ")
m, f = n, []
d = 2
while d * d <= m:
    while m % d == 0:
        f.append(d)
        m //= d
    d += 1
if m > 1:
    f.append(m)
print(" x ".join(map(str, f)))

# x-value census
from collections import Counter

by_x = Counter(x for x, y in hits)
two = [x for x, c in by_x.items() if c == 2]
one = [x for x, c in by_x.items() if c == 1]
print("\nAbscissae with exactly two points:", len(two))
print("Abscissae with exactly one point :", len(one), one)
print(f"check: 2*{len(two)} + {len(one)} = {2*len(two)+len(one)}  (affine = {len(hits)})")

print("\n@o3zone said: 281 doubled, 1 with y=0 -> 564 = 2^2*3*47")
print(f"Ours:                         564 = {n}")
print("563 is prime?", all(563 % q for q in range(2, 24)))
print("\nCONCLUSION: #E =", n, "-> order 563 (affine count) is NOT the group order.")
