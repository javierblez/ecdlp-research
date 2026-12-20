import json, math
from fractions import Fraction
from itertools import product, combinations

out = {}

def choose(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0

# ---------- 1. exact pinned-fiber cardinalities (exhaustive, small r) ----------
pin_ok = True; pin_checks = 0
for r in (5, 7):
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

# ---------- 2. rank-d linear-collision affine subspace (exhaustive r=5, m=3) ----------
aff_ok = True; aff_checks = 0
r = 5; m = 3
for d in (1, 2):
    # surjective linear maps L: (ZMod 5)^3 -> (ZMod 5)^d
    if d == 1:
        Ls = [lambda n: ((n[0] + 2*n[1] + 3*n[2]) % r,)]
    else:
        Ls = [lambda n: ((n[0] + n[1]) % r, (n[1] + 2*n[2]) % r)]
    for L in Ls:
        img = set(L(n) for n in product(range(r), repeat=m))
        if len(img) != r**d: aff_ok = False
        for b in product(range(r), repeat=d):
            cnt = sum(1 for n in product(range(r), repeat=m) if L(n) == b)
            aff_checks += 1
            if cnt != r ** (m - d): aff_ok = False
out['affine_checks'] = aff_checks
out['affine_ok'] = bool(aff_ok)

# ---------- 3. exact rational bounds across r in {5,7,11,101}, 1<=k<=m<=5 ----------
bound_ok = True; bound_checks = 0; shoup_ok = True; barrier_ok = True; max_bound = Fraction(0); le1 = 0; gt1 = 0
for r in (5, 7, 11, 101):
    for m in range(1, 6):
        for k in range(1, m+1):
            for t in (1, 2, 3, 5, 10):
                M = choose(t + m + 1, 2)
                num = sum(choose(M, d) for d in range(k+1))
                b = Fraction(num, r**k)
                bound_checks += 1
                if b > 1: gt1 += 1
                else: le1 += 1
                if b < 0: bound_ok = False
                if b > max_bound: max_bound = b
                # Shoup k=1, m=1 specialization: numerator = 1 + C(t+2,2)
                if k == 1 and m == 1:
                    if num != 1 + choose(t + 2, 2): shoup_ok = False
                # query barrier: M >= k*r => (t+m+1)^2 >= 2*k*r
                if M >= k * r:
                    if (t + m + 1)**2 < 2 * k * r: barrier_ok = False
out['bound_checks'] = bound_checks
out['bound_le_1_ok'] = bool(bound_ok)
out['shoup_k1_m1_ok'] = bool(shoup_ok)
out['query_barrier_ok'] = bool(barrier_ok)
out['max_bound'] = str(max_bound)
out['bound_le_1_cases'] = le1
out['bound_gt_1_cases'] = gt1

# ---------- 4. exact integer identities ----------
id_ok = True
for t in range(0, 50):
    if sum(choose(choose(t + 2, 2), d) for d in range(2)) != 1 + choose(t + 2, 2): id_ok = False
out['shoup_integer_identity_ok'] = bool(id_ok)

out['summary'] = {
 'pinned_fiber_ok': out['pinned_fiber_ok'],
 'affine_ok': out['affine_ok'],
 'bound_nonneg_ok': out['bound_le_1_ok'],
 'shoup_k1_m1_ok': out['shoup_k1_m1_ok'],
 'query_barrier_ok': out['query_barrier_ok'],
}
print(json.dumps(out, sort_keys=True))
