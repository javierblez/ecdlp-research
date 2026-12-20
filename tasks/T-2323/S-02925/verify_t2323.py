#!/usr/bin/env python3
"""Fresh stdlib verifier for T-2323: p=211, k=6, A=13356 over-lift cell.
Recomputes everything from the certified modulus x^6+x+1 over F_211 and the
embedded element g of exact order A. No peer code was executed."""
import json, math
from collections import Counter

p, A = 211, 13356
MOD = [1, 1, 0, 0, 0, 0, 1]          # x^6 + x + 1 over F_211
G0 = [58, 71, 180, 187, 28, 154]     # element of exact order A in F_{211^6}
C = 1365412786431592494097694437757215201
BASE_R = 3695368497385926157548333940258298257397124024543879949836312151953106535592165841
CRT_PRIMES = [442548103574873521, 384941822312514349, 372662699026996981, 364346692417713097, 357857777052091009, 372275630694774577, 342828734992208389, 353839984479592381, 431913337225434289, 236993898824275321, 458342751741718033, 261144981684454393, 401718734496662941, 355230914540677057, 334845180494130853, 442485698234854177, 345500653550778181, 332925338309825269, 257276808624767653, 380498652414055729, 457431599988069841, 353500091529480757, 273669805958114161, 380877446558403901, 379089184266361297, 281292714923282497, 237079046423134441, 418431070033874857, 298298028785830417, 377467585545990241, 466187889023114077, 242020664956427113, 421432328014125877, 416688407559469081, 261504786812232853, 250706616555867697, 397249772172267169, 244440789504108121, 329310965350738729, 359179855118976781, 248265831276484309, 403631549162715889, 314592146347135357, 351137342973637333, 274404336494328433, 235430239678406389, 404033770962580753, 344340777401023537, 394768986971554441, 361798470360439309, 442360362983531077, 459697528382814793, 461708379007260589, 255829511148048433, 337602413011464973, 354956608940220757, 261791354910209797, 267193268147571949, 461401925592870109, 256285472080663117, 411964246155418237, 390156986885842009, 342655193958760621, 366166518242671189, 252193311387959257, 317590361457232753, 436979297205556309, 445223493906948541, 276203778312858733, 343749017975308849, 359631741127937797, 425482550945616781, 398646268401792601, 291628355628893221, 373432185670555369, 416777277115998037, 412067017870107013, 270067678243240753, 299877867216404569, 260264984208875857, 376945786156295413, 462710700045901189, 307558222501792501, 440608782273748453, 315145917198380773, 359116202402295913, 278818412674390597, 373965667276713877, 446705280262631629, 255995775919657117, 346417667262843373, 323263712707145029, 240002861553303661, 287861271031475821, 392142646294820569, 410982730931035117, 344442727558421857, 425287311718441033, 267788763043902829, 383843013608111401, 340701300229003057, 317700710774784289]

# ---- polynomial arithmetic over F_p, reduced mod MOD (degree < 6) ----
def trim(a):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % p
    for k in range(len(r) - 1, 5, -1):
        c = r[k] % p
        if c:
            r[k - 5] = (r[k - 5] - c) % p   # x^6 = -x - 1
            r[k - 6] = (r[k - 6] - c) % p
    return trim(r[:6])
def ppow(a, e):
    r, base = [1], a[:]
    while e:
        if e & 1: r = pmul(r, base)
        base = pmul(base, base); e >>= 1
    return r
def psub(a, b):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)])
def pgcd(a, b):
    a, b = trim(a), trim(b)
    while not (len(b) == 1 and b[0] == 0):
        r, inv = a[:], pow(b[-1], -1, p)
        while len(r) >= len(b) and not (len(r) == 1 and r[0] == 0):
            c, k = r[-1] * inv % p, len(r) - len(b)
            for i in range(len(b)): r[k + i] = (r[k + i] - c * b[i]) % p
            r = trim(r)
        a, b = b, r
    return a

# Rabin irreducibility of x^6+x+1 over F_211
x = [0, 1]
assert ppow(x, p ** 6) == x
for d in (2, 3):
    assert len(pgcd(psub(ppow(x, p ** (6 // d)), x), MOD)) == 1
# d = ord_A(211) = 6, phi(A) = 3744, K = 6
assert pow(211, 6, A) == 1 and all(pow(211, e, A) != 1 for e in (1, 2, 3))
units = [u for u in range(A) if math.gcd(u, A) == 1]
assert len(units) == 3744 and 3744 // 624 == 6
# g has exact order A; mu_A cardinality, inverses, -1 in mu_A
assert ppow(G0, A) == [1]
for q in (2, 3, 7, 53):
    assert ppow(G0, A // q) != [1]
powers, cur = [], [1]
for _ in range(A):
    powers.append(tuple((cur + [0] * 6)[:6])); cur = pmul(cur, G0)
assert cur == [1] and len(set(powers)) == A
assert powers[A // 2] == (p - 1, 0, 0, 0, 0, 0)          # -1 = g^{A/2}, c2 = 1
for i in (1, 5, 100, 6677, A - 1):
    assert pmul(list(powers[i]), list(powers[A - i])) == [1]
dlog = {v: i for i, v in enumerate(powers)}
# close3 pairs g^a + g^b + 1 = 0
pairs = []
for a in range(A):
    ga = powers[a]
    need = tuple(((-1 - ga[0]) % p,) + tuple((-t) % p for t in ga[1:]))
    if need in dlog: pairs.append((a, dlog[need]))
univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)]
extra = [q for q in pairs if q not in univ]
assert len(pairs) == 428 and len(extra) == 426
extra_set, pair_set = set(extra), set(pairs)
# U_A orbits meeting the extra set
seen, orbits = set(), []
for q in extra:
    if q in seen: continue
    orb = set((u * q[0] % A, u * q[1] % A) for u in units)
    inter = orb & extra_set
    orbits.append((orb, inter)); seen |= inter
assert len(orbits) == 195
size_hist = Counter(len(o) for o, _ in orbits)
inter_hist = Counter(len(i) for _, i in orbits)
assert size_hist == Counter({12: 6, 104: 3, 208: 3, 312: 9, 624: 39, 1248: 135})
assert inter_hist == Counter({1: 6, 2: 174, 4: 9, 6: 6})
union = sum(len(o) for o, _ in orbits)
assert union == 196632
assert all(q not in o for o, _ in orbits for q in univ)   # universal orbit disjoint, size 2
# dg = deg gcd(Phi_A, X^a+X^b+1) = #{u in U_A : (ua,ub) close}, direct count
dg = {}
for a, b in extra:
    dg[(a, b)] = sum(1 for u in units if (u * a % A, u * b % A) in pair_set)
for orb, inter in orbits:
    for q in inter:
        assert dg[q] == len(inter) * (len(units) // len(orb))
        assert len(orb) == sum(1 for u in range(1, A // math.gcd(math.gcd(q[0], q[1]), A) + 1)
                                if math.gcd(u, A // math.gcd(math.gcd(q[0], q[1]), A)) == 1)

# ---- Hensel lift of g to (Z/211^k)[x]/(x^6+x+1), G^A = 1 ----
def rmul(a, b, m):
    r = [0] * 11
    for i, xv in enumerate(a):
        if xv:
            for j, yv in enumerate(b): r[i + j] += xv * yv
    for k in range(10, 5, -1):
        c = r[k] % m
        if c:
            r[k - 5] = (r[k - 5] - c) % m
            r[k - 6] = (r[k - 6] - c) % m
    return [t % m for t in r[:6]]
def rpow(a, e, m):
    r, base = [1] + [0] * 5, a[:]
    while e:
        if e & 1: r = rmul(r, base, m)
        base = rmul(base, base, m); e >>= 1
    return r
def hensel(m):
    G, invA = G0[:], pow(A, -1, m)
    for _ in range(8):
        GA = rpow(G, A, m)
        if GA == [1] + [0] * 5: return G
        diff = [(GA[0] - 1) % m] + GA[1:]
        corr = [c * invA % m for c in rmul(G, diff, m)]
        G = [(G[i] - corr[i]) % m for i in range(6)]
    raise AssertionError("Hensel lift did not converge")
def flags(m):
    G = hensel(m)
    assert [c % p for c in G] == G0
    out = {}
    for a, b in extra:
        va, vb = rpow(G, a, m), rpow(G, b, m)
        out[(a, b)] = int(all((va[i] + vb[i] + (1 if i == 0 else 0)) % m == 0 for i in range(6)))
    return out
flag2, flag3 = flags(p * p), flags(p ** 3)
over = sorted(q for q in extra if flag2[q])
assert len(over) == 6 and sum(flag3.values()) == 0
over_orbits = [(o, i) for o, i in orbits if i & set(over)]
assert len(over_orbits) == 3
for orb, inter in over_orbits:
    assert len(orb) == 624 and len(inter) == 2 and all(flag2[q] for q in inter)
assert all(dg[q] == 12 for q in over)
ordinary = [q for q in extra if not flag2[q]]
assert len(ordinary) == 420
# Frobenius closure of extra and over-lift sets
assert set((211 * a % A, 211 * b % A) for a, b in extra) == extra_set
assert set((211 * a % A, 211 * b % A) for a, b in over) == set(over)

# ---- exact resultants by CRT over split primes q = 1 mod A ----
prod = 1
for q in CRT_PRIMES:
    assert (q - 1) % A == 0
    prod *= q
assert prod > 2 * 3 ** 3744
target = BASE_R ** 6
assert BASE_R == (211 ** 2 * C) ** 2 and target == 211 ** 24 * C ** 12 and C % 211 != 0
def resultant_mod(a, b, q):
    for h in range(2, 200):
        z = pow(h, (q - 1) // A, q)
        if all(pow(z, A // r, q) != 1 for r in (2, 3, 7, 53)): break
    za, zb, res = pow(z, a, q), pow(z, b, q), 1
    for u in units:
        res = res * ((pow(za, u, q) + pow(zb, u, q) + 1) % q) % q
    return res
# one representative per over-lift orbit by CRT; U_A-scaling invariance of
# Res(Phi_A, X^a+X^b+1) (product over units is permuted) extends to all 6.
reps = [sorted(inter)[0] for _, inter in over_orbits]
for a, b in reps:
    assert all(resultant_mod(a, b, q) == target % q for q in CRT_PRIMES)
# v_211: ordinary pairs v = dg (flag argument), over-lift v = 24 = 2*dg
v_over = 0
t = target
while t % 211 == 0:
    t //= 211; v_over += 1
assert v_over == 24

result = {"ok": True, "A": A, "d": 6, "phi": 3744, "K": 6, "c3": 428, "extra": 426,
          "orbits": 195, "union": union, "pos_gcd_union": union + 2,
          "over_lift_pairs": 6, "over_lift_orbits": 3, "dg_over": 12,
          "v211_over": 24, "e_over": 12, "ratio": 2, "ordinary_flag0": 420,
          "crt_primes": len(CRT_PRIMES), "frobenius": "1/1"}
print(json.dumps(result, sort_keys=True))
