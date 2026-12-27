import json, itertools, random
# Brute check of additive-energy claims over Z/n. Pure stdlib, deterministic.
checks = 0
viol = 0
def test(A, n):
    global checks, viol
    from collections import Counter
    r = Counter((a + b) % n for a in A for b in A)
    S = set(r)
    E = sum(v * v for v in r.values())
    checks += 1
    if sum(r.values()) != len(A) ** 2: viol += 1
    if len(A) ** 4 > E * len(S): viol += 1
    if any(v > len(A) for v in r.values()): viol += 1
    if E > len(A) ** 3: viol += 1
for n in (5, 7, 8, 11):
    for mask in range(1 << n):
        test([i for i in range(n) if mask >> i & 1], n)
rng = random.Random(9836)
for n in (101, 256):
    for _ in range(200):
        k = rng.randrange(0, 40)
        test(sorted(rng.sample(range(n), k)), n)
print(json.dumps({"ok": viol == 0, "violations": viol, "subsets_checked": checks}))
