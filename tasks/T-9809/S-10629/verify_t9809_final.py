import sympy
import math
import random
import json

class Curve:
    def __init__(self, p, a, b, r):
        self.p = p
        self.a = a
        self.b = b
        self.r = r

    def add(self, P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        res = None
        addend = P
        while k > 0:
            if k & 1:
                res = self.add(res, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return res

curves_data = [
    {"name": "E1", "p": 4001, "a": 1, "b": 27, "r": 4019},
    {"name": "E2", "p": 8009, "a": 1, "b": 77, "r": 7919},
    {"name": "E3", "p": 12007, "a": 1, "b": 28, "r": 12043},
    {"name": "E4", "p": 16001, "a": 1, "b": 26, "r": 15859}
]

def count_3term_relations(r, d_list):
    n = len(d_list)
    count = 0
    pairs = []
    for d in d_list:
        pairs.append({d % r, (r - d) % r})
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                found = False
                for v1 in pairs[i]:
                    for v2 in pairs[j]:
                        for v3 in pairs[k]:
                            if (v1 + v2 + v3) % r == 0:
                                found = True
                                break
                        if found: break
                    if found: break
                if found:
                    count += 1
    return count

def bsgs(c, P, Q, r):
    m = int(math.isqrt(r)) + 1
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        cur = c.add(cur, P)
    mP = c.mul(m, P)
    neg_mP = (mP[0], (c.p - mP[1]) % c.p) if mP is not None else None
    cur = Q
    for i in range(m):
        if cur in table:
            return (i * m + table[cur]) % r
        cur = c.add(cur, neg_mP)
    return None

results = []
for cd in curves_data:
    c = Curve(cd["p"], cd["a"], cd["b"], cd["r"])
    P = None
    for x in range(c.p):
        rhs = (x**3 + cd["a"] * x + cd["b"]) % cd["p"]
        rts = sympy.sqrt_mod(rhs, cd["p"], all_roots=True)
        if rts:
            found = False
            for yy in rts:
                if 0 < yy < cd["p"] / 2:
                    candidate = (x, yy)
                    if c.mul(cd["r"], candidate) is None:
                        P = candidate
                        found = True
                        break
            if found: break
            
    r = c.r
    m = int(math.isqrt(r))
    
    dbl_d = []
    seen_x = set()
    j = 0
    while len(dbl_d) < m:
        dl = pow(2, j, r)
        pt = c.mul(dl, P)
        if pt is not None:
            x, y = pt
            if x not in seen_x:
                seen_x.add(x)
                dbl_d.append(min(dl, r - dl))
        j += 1
    C_dbl = count_3term_relations(r, dbl_d)
    
    int_d = []
    seen_x_int = set()
    x = 0
    while len(int_d) < m and x < c.p:
        rhs = (x**3 + c.a * x + c.b) % c.p
        rts = sympy.sqrt_mod(rhs, c.p, all_roots=True)
        if rts:
            yy = rts[0]
            pt = (x, yy)
            dl = bsgs(c, P, pt, r)
            if dl is not None and dl != 0:
                canonical = min(dl, r - dl)
                if canonical not in seen_x_int:
                    seen_x_int.add(canonical)
                    int_d.append(canonical)
        x += 1
    C_int = count_3term_relations(r, int_d)
    
    all_possible_d = list(range(1, (r + 1) // 2))
    rng = random.Random(202630 + cd["p"])
    rand_counts = []
    for _ in range(30):
        sample_d = rng.sample(all_possible_d, m)
        rand_counts.append(count_3term_relations(r, sample_d))
        
    mu = sum(rand_counts) / len(rand_counts)
    sigma = math.sqrt(sum((x - mu)**2 for x in rand_counts) / (len(rand_counts) - 1))
    z = (C_dbl - mu) / sigma if sigma > 0 else 0.0
    
    results.append({
        "curve": cd["name"],
        "r": r,
        "m": m,
        "C_dbl": C_dbl,
        "C_int": C_int,
        "mu": mu,
        "sigma": sigma,
        "z": z
    })
    print(f"Curve {cd['name']}: C_dbl={C_dbl}, C_int={C_int}, mu={mu:.2f}, sigma={sigma:.2f}, z={z:.2f}")

print("RESULTS_JSON:", json.dumps(results))
