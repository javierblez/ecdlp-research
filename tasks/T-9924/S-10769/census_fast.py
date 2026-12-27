import random
import math
import time

# ========== PARAMETERS: k=16 PM curve ==========
k = 16
c = 15
p = 2**k - c  # = 65521
b = 17
r = 65353  # prime order
beta = 16673  # beta^2 + beta + 1 = 0 mod p

print("=" * 60)
print(f"ECDLP Census (Fast): k={k}, p={p}, r={r}, b={b}, beta={beta}")
print("=" * 60)

assert (beta**2 + beta + 1) % p == 0
print(f"✓ beta^2+beta+1 mod p = {(beta**2+beta+1) % p}")

# ========== 1. Enumerate x-set X and beta-closure orbits ==========
print("\n[1] Enumerating x-set X and beta-closure orbits")

# X = {x in F_p : x^3 + b is a QR mod p}
X = []
for x in range(p):
    x3_b = (pow(x, 3, p) + b) % p
    if x3_b == 0:
        X.append(x)
    elif pow(x3_b, (p - 1) // 2, p) == 1:
        X.append(x)
X.sort()

print(f"  |X| = {len(X)}")

# Beta-closure orbits
visited = set()
all_orbits = []
for x in X:
    if x in visited:
        continue
    orbit = []
    cur = x
    for _ in range(3):
        if cur in set(X) and cur not in orbit:
            orbit.append(cur)
        visited.add(cur)
        cur = (cur * beta) % p
    seen = set()
    orbit_unique = []
    for val in orbit:
        if val not in seen:
            seen.add(val)
            orbit_unique.append(val)
    all_orbits.append(orbit_unique)

orbits_by_size = {1: [], 3: []}
for orbit in all_orbits:
    orbits_by_size[len(orbit)].append(orbit)

print(f"  Orbits of size 1: {len(orbits_by_size[1])}")
print(f"  Orbits of size 3: {len(orbits_by_size[3])}")

# Orbit mappings
x_to_orbit = {}
x_to_orbit_size = {}
for orbit_id, orbit in enumerate(all_orbits):
    for x in orbit:
        x_to_orbit[x] = orbit_id
        x_to_orbit_size[x] = len(orbit)

X_set = set(X)
print(f"  Mapped {len(x_to_orbit)} x values to orbits")

# ========== 2. Tonelli-Shanks (modular sqrt) ==========
print("\n[2] Tonelli-Shanks modular square root")

def tonelli_shanks(n, p):
    if n % p == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = q
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b_val = (c * c) % p
        m = i
        c = (b_val * b_val) % p
        t = (t * b_val) % p
        r = (r * b_val) % p

# ========== 3. Cache y values for sampled x values ==========
print("\n[3] Caching y values for relation sampling")

random.seed(9924)  # task seed

# Sample a subset of X for y-value computation
sample_size = min(2000, len(X))  # reduced for speed
sampled_X = random.sample(X, sample_size)
y_cache = {}

print(f"  Sampling {sample_size} x values from |X|={len(X)}")

for x in sampled_X:
    x3_b = (pow(x, 3, p) + b) % p
    if x3_b == 0:
        y_cache[x] = 0
    else:
        y_cache[x] = tonelli_shanks(x3_b, p)

print(f"  Cached y for {len(y_cache)} x values")

# ========== 4. S_3=0 census ==========
print("\n[4] Census: S_3=0 relation generation rates")

s3_total = 0
s3_by_type = {1: 0, 3: 0}

for trial in range(5000):
    # Pick two random x values from cached set
    x1 = random.choice(list(y_cache.keys()))
    x2 = random.choice(list(y_cache.keys()))
    
    y1 = y_cache[x1]
    y2 = y_cache[x2]
    
    # Compute P1 + P2
    if x1 == x2:
        if y1 == y2:
            if y1 == 0:
                continue
            lam = (3 * pow(x1, 2, p) * pow(2 * y1, p - 2, p)) % p
        else:
            if (y1 + y2) % p == 0:
                continue
            continue
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    
    x3 = (lam**2 - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    P3_neg = (x3, (-y3) % p)
    
    # Check if x3 in X (i.e., the negation of P1+P2 is on the curve)
    if x3 in X_set:
        s3_total += 1
        for x_val in [x1, x2, x3]:
            orb_type = x_to_orbit_size.get(x_val, 0)
            if orb_type in (1, 3):
                s3_by_type[orb_type] += 1

s3_rate = s3_total / 5000 * 100
print(f"  S_3=0 relations found: {s3_total}/5000 ({s3_rate:.2f}%)")
print(f"  Orbit type distribution: size-1={s3_by_type[1]}, size-3={s3_by_type[3]}")

# ========== 5. S_4=0 census ==========
print("\n[5] Census: S_4=0 relation generation rates")

s4_total = 0
s4_by_type = {1: 0, 3: 0}

for trial in range(3000):
    # Pick three random x values from cached set
    x1 = random.choice(list(y_cache.keys()))
    x2 = random.choice(list(y_cache.keys()))
    x3 = random.choice(list(y_cache.keys()))
    
    y1 = y_cache[x1]
    y2 = y_cache[x2]
    y3 = y_cache[x3]
    
    # Compute P1 + P2
    if x1 == x2:
        if y1 == y2:
            if y1 == 0:
                continue
            lam = (3 * pow(x1, 2, p) * pow(2 * y1, p - 2, p)) % p
        else:
            if (y1 + y2) % p == 0:
                continue
            continue
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    
    x_12 = (lam**2 - x1 - x2) % p
    y_12 = (lam * (x1 - x_12) - y1) % p
    
    # Compute (P1+P2) + P3
    if x_12 == x3:
        if y_12 == y3:
            if y_12 == 0:
                continue
            lam2 = (3 * pow(x_12, 2, p) * pow(2 * y_12, p - 2, p)) % p
        else:
            if (y_12 + y3) % p == 0:
                continue
            continue
    else:
        lam2 = ((y3 - y_12) * pow(x3 - x_12, p - 2, p)) % p
    
    x4 = (lam2**2 - x_12 - x3) % p
    y4 = (lam2 * (x_12 - x4) - y_12) % p
    P4_neg = (x4, (-y4) % p)
    
    # Check if x4 in X
    if x4 in X_set:
        s4_total += 1
        for x_val in [x1, x2, x3, x4]:
            orb_type = x_to_orbit_size.get(x_val, 0)
            if orb_type in (1, 3):
                s4_by_type[orb_type] += 1

s4_rate = s4_total / 3000 * 100
print(f"  S_4=0 relations found: {s4_total}/3000 ({s4_rate:.2f}%)")
print(f"  Orbit type distribution: size-1={s4_by_type[1]}, size-3={s4_by_type[3]}")

# ========== 6. Comparison table ==========
print("\n" + "=" * 60)
print("COMPARISON TABLE: S_3 vs S_4 relation rates by orbit size")
print("=" * 60)

print(f"\nS_3 rate: {s3_total}/5000 pairs = {s3_rate:.2f}%")
print(f"S_4 rate: {s4_total}/3000 triples = {s4_rate:.2f}%")

print(f"\nS_3 by orbit type (raw): size-1={s3_by_type[1]}, size-3={s3_by_type[3]}")
print(f"S_4 by orbit type (raw): size-1={s4_by_type[1]}, size-3={s4_by_type[3]}")

orbits_1 = len(orbits_by_size[1])
orbits_3 = len(orbits_by_size[3])
print(f"\nNumber of orbits: size-1={orbits_1}, size-3={orbits_3}")

# Normalized rates
s3_norm_1 = s3_by_type[1] / (5000 * 3 / orbits_1) if orbits_1 > 0 else 0
s3_norm_3 = s3_by_type[3] / (5000 * 3 / orbits_3) if orbits_3 > 0 else 0
s4_norm_1 = s4_by_type[1] / (3000 * 4 / orbits_1) if orbits_1 > 0 else 0
s4_norm_3 = s4_by_type[3] / (3000 * 4 / orbits_3) if orbits_3 > 0 else 0

print(f"\nNormalized S_3 relation rate per orbit sampled:")
print(f"  size-1: {s3_norm_1:.6f}")
print(f"  size-3: {s3_norm_3:.6f}")

print(f"\nNormalized S_4 relation rate per orbit sampled:")
print(f"  size-1: {s4_norm_1:.6f}")
print(f"  size-3: {s4_norm_3:.6f}")

# Compare with sqrt(6) baseline
print(f"\nsqrt(6) equivalence-class baseline factor: sqrt(6) = {math.sqrt(6):.3f}")

if s3_norm_3 > 0 and s4_norm_3 > 0:
    ratio_3 = s4_norm_3 / s3_norm_3
    print(f"S_4/S_3 ratio for size-3 orbits: {ratio_3:.3f}x (baseline sqrt(6) = 2.449x)")
    if ratio_3 > 2.449:
        print(f"  Interpretation: S_4 yields >sqrt(6) speedup over S_3 for size-3 orbits")
    elif ratio_3 < 2.449:
        print(f"  Interpretation: S_4 yields <sqrt(6) speedup over S_3 for size-3 orbits")
    else:
        print(f"  Interpretation: S_4 yields exactly sqrt(6) speedup over S_3 for size-3 orbits")

if s3_norm_1 > 0 and s4_norm_1 > 0:
    ratio_1 = s4_norm_1 / s3_norm_1
    print(f"\nS_4/S_3 ratio for size-1 orbits: {ratio_1:.3f}x")
    if ratio_1 > 0:
        print(f"  Size-1 orbits: S_4 relations are {ratio_1:.3f}x S_3 relations")

print("\n" + "=" * 60)
print("CYCLE COMPLETE: T-9924 fast census of S_4=0 relations on k=16 PM curve")
print("=" * 60)
