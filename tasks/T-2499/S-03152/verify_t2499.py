import json, math
from fractions import Fraction
from itertools import product, combinations

out = {}
def choose(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0

# ---------- 1. exact pinned-fiber cardinalities (exhaustive, small r) ----------
pin_ok = True; pin_checks = 0
for r in (7, 13):
    for m in range(1, 4):
        tuples = list(product(range(r), repeat=m))
        for k in range(0, m+1):
            for I in combinations(range(m), k):
                c = tuple((i*3 + 1) % r for i in range(m))
                cnt = sum(1 for n in tuples if all(n[i] == c[i] for i in I))
                pin_checks += 1
                if cnt != r ** (m - k): pin_ok = False
out['pinned_fiber_checks'] = pin_checks
out['pinned_fiber_ok'] = bool(pin_ok)

# ---------- 2. G6 threshold bound across r in {7,13,19,103}, 1<=k<=m<=5 ----------
bound_checks = 0; le1 = 0; gt1 = 0; nonneg_ok = True; max_bound = Fraction(0)
shoup_ok = True; barrier_ok = True; g6num_ok = True
for r in (7, 13, 19, 103):
    for m in range(1, 6):
        for k in range(1, m+1):
            for t in (1, 2, 3, 5, 10):
                M = choose(t + m + 1, 2)
                num = sum(6**d * choose(M, d) for d in range(k+1))
                b = Fraction(num, r**k)
                bound_checks += 1
                if b < 0: nonneg_ok = False
                if b > 1: gt1 += 1
                else: le1 += 1
                if b > max_bound: max_bound = b
                # k=1, m=1 specialization: numerator = 1 + 6*C(t+2,2)
                if k == 1 and m == 1:
                    if num != 1 + 6 * choose(t + 2, 2): shoup_ok = False
                # query barrier: 6*M >= k*r => k*r <= 3*(t+m+1)^2
                if 6 * M >= k * r:
                    if k * r > 3 * (t + m + 1)**2: barrier_ok = False
out['bound_checks'] = bound_checks
out['bound_nonneg_ok'] = bool(nonneg_ok)
out['bound_le_1_cases'] = le1
out['bound_gt_1_cases'] = gt1
out['max_bound'] = str(max_bound)
out['g6_shoup_k1_m1_ok'] = bool(shoup_ok)
out['query_barrier_ok'] = bool(barrier_ok)

# ---------- 3. G6 numerator identities ----------
id_ok = True
for t in range(0, 40):
    M = choose(t + 2, 2)
    if sum(6**d * choose(M, d) for d in range(2)) != 1 + 6 * M: id_ok = False
out['g6_integer_identity_ok'] = bool(id_ok)

# ---------- 4. G6 group of order 6 in ZMod r (r = 1 mod 3), lam^2 + lam + 1 = 0 ----------
g6_ok = True; g6_checks = 0
for r in (7, 13, 19, 103):
    lams = [l for l in range(r) if (l*l + l + 1) % r == 0]
    if len(lams) != 2: g6_ok = False
    for lam in lams:
        orbit = set()
        for a in (1, -1):
            for e in (0, 1, 2):
                orbit.add((a * pow(lam, e, r)) % r)
        g6_checks += 1
        if len(orbit) != 6: g6_ok = False
out['g6_group_checks'] = g6_checks
out['g6_group_order6_ok'] = bool(g6_ok)

out['summary'] = {
 'pinned_fiber_ok': out['pinned_fiber_ok'],
 'bound_nonneg_ok': out['bound_nonneg_ok'],
 'g6_shoup_k1_m1_ok': out['g6_shoup_k1_m1_ok'],
 'query_barrier_ok': out['query_barrier_ok'],
 'g6_group_order6_ok': out['g6_group_order6_ok'],
}
print(json.dumps(out, sort_keys=True))
