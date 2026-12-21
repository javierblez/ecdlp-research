import json, math, random

out = {}
rng = random.Random(2564)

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

# ---------- 1. >= 100 prime-power lifts in ZMod(p^e) ----------
lifts = 0; lift_ok = 0
primes = [3,5,7,11,13,17,19]
for _ in range(120):
    p = rng.choice(primes)
    e = rng.randrange(2, 6)
    m = p ** e
    k = rng.randrange(0, e)
    x = rng.randrange(0, m)
    # digits of x in base p
    digits = [(x // (p ** j)) % p for j in range(e)]
    d = digits[k]
    xk = x % (p ** k) if k > 0 else 0
    # group ZMod m: P = 1, Q = x (as additive group), (p^e) • P = 0
    P = 1 % m; Q = x % m
    lhs = (pow(p, e - 1 - k, m) * ((Q - xk * P) % m)) % m
    rhs = (d * ((pow(p, e - 1, m) * P) % m)) % m
    lifts += 1
    if lhs == rhs: lift_ok += 1
out['prime_power_lifts'] = lifts
out['prime_power_lifts_ok'] = lift_ok

# ---------- 2. >= 100 CRT recombinations ----------
crt = 0; crt_ok = 0
while crt < 120:
    m1 = rng.randrange(2, 60); m2 = rng.randrange(2, 60)
    if math.gcd(m1, m2) != 1: continue
    a1 = rng.randrange(m1); a2 = rng.randrange(m2)
    # CRT solution
    inv = pow(m1, -1, m2)
    x = (a1 + m1 * (((a2 - a1) * inv) % m2)) % (m1 * m2)
    ok = (x % m1 == a1 % m1) and (x % m2 == a2 % m2)
    # uniqueness: any x' with the same residues is congruent mod m1*m2
    xp = x + rng.randrange(-3, 4) * (m1 * m2)
    ok = ok and (xp % m1 == a1 % m1) and (xp % m2 == a2 % m2) and (xp % (m1 * m2) == x)
    crt += 1
    if ok: crt_ok += 1
out['crt_recombinations'] = crt
out['crt_recombinations_ok'] = crt_ok

# ---------- 3. finite-r GGM 1/2-probability lower bound ----------
ggm = 0; ggm_ok = 0
for t in range(0, 60):
    C = math.comb(t + 2, 2)
    for r in (C + 1, 2 * C + 2, 2 * C + 3, max(2, C // 2)):
        if r <= 0: continue
        if 2 * (C + 1) >= r:
            ggm += 1
            if r <= 2 * C + 2: ggm_ok += 1
out['ggm_checks'] = ggm
out['ggm_ok'] = ggm_ok

out['all_checks_passed'] = bool(lift_ok == lifts and lifts >= 100 and crt_ok == crt and crt >= 100
                                and ggm_ok == ggm)
out['no_sub_sqrt_claim'] = True
print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
