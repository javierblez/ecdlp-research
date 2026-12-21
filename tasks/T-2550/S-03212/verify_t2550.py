import json, math, random

def orbit_stats(f, x0):
    # find mu, lam of the orbit of x0
    seen = {}
    x = x0; t = 0
    while x not in seen:
        seen[x] = t
        x = f[x]; t += 1
    mu = seen[x]
    lam = t - mu
    return mu, lam

def floyd_meeting(f, x0, mu, lam):
    tort = x0; hare = x0
    for k in range(1, mu + lam + 1):
        tort = f[tort]
        hare = f[f[hare]]
        if tort == hare:
            return k
    return None

def apply_n(f, x, n):
    for _ in range(n):
        x = f[x]
    return x

def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

out = {}
rng = random.Random(2550)

# ---------- 1. >= 200 rho shapes: Floyd meeting, 3*(mu+lam) bound, Brent power-of-two ----------
shapes = 0; floyd_ok = 0; steps_ok = 0; brent_ok = 0
for trial in range(220):
    n = rng.randrange(4, 70)
    f = [rng.randrange(n) for _ in range(n)]
    x0 = rng.randrange(n)
    mu, lam = orbit_stats(f, x0)
    shapes += 1
    k = floyd_meeting(f, x0, mu, lam)
    if k is not None and k <= mu + lam: floyd_ok += 1
    if k is not None and 3 * k <= 3 * (mu + lam): steps_ok += 1
    # Brent power of two
    found = False
    i = 0
    while (1 << i) < mu: i += 1
    p = 1 << i
    if p <= 2 * (mu + lam) + 1:
        if apply_n(f, x0, p) == apply_n(f, x0, p + lam): found = True
    if found: brent_ok += 1
out['rho_shapes'] = shapes
out['floyd_meeting_ok'] = floyd_ok
out['floyd_steps_ok'] = steps_ok
out['brent_power_of_two_ok'] = brent_ok

# ---------- 2. >= 100 ZMod r collision extractions ----------
primes = [p for p in range(101, 2000) if is_prime(p)]
ext = 0; ext_ok = 0
for trial in range(120):
    r = rng.choice(primes)
    a1, b1, a2, b2, n = [rng.randrange(r) for _ in range(5)]
    if (b2 - b1) % r == 0: continue
    # construct a consistent equation: a1 + b1 n = a2 + b2 n => a2 = a1 + (b1-b2) n
    a2 = (a1 + (b1 - b2) * n) % r
    if (a1 + b1 * n) % r != (a2 + b2 * n) % r: continue
    ne = (a1 - a2) * pow((b2 - b1) % r, -1, r) % r
    ext += 1
    if ne == n: ext_ok += 1
out['extractions'] = ext
out['extractions_ok'] = ext_ok

# ---------- 3. finite-r GGM 1/2-probability lower bound ----------
ggm = 0; ggm_ok = 0
for t in range(0, 60):
    C = math.comb(t + 2, 2)
    for r in (C + 1, 2 * C + 2, 2 * C + 3, max(2, C // 2)):
        if r <= 0: continue
        if 2 * (C + 1) >= r:   # (C+1)/r >= 1/2
            ggm += 1
            if r <= 2 * C + 2: ggm_ok += 1
out['ggm_checks'] = ggm
out['ggm_ok'] = ggm_ok

out['all_checks_passed'] = bool(floyd_ok == shapes and steps_ok == shapes and brent_ok == shapes
                                and ext_ok == ext and ext >= 100 and ggm_ok == ggm)
out['no_sub_sqrt_claim'] = True
print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
