#!/usr/bin/env python3
import random
import math
import json
import sys

def sqrt_mod(n, p):
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) == 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 0
        temp = t
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        if i == m:
            return None
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r

def point_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def point_double(P, a, p):
    if P is None: return None
    x1, y1 = P
    if y1 == 0: return None
    lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    x3 = (lam * lam - 2 * x1) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def scalar_mult(k, P, a, p):
    if k == 0 or P is None: return None
    res = None
    curr = P
    while k > 0:
        if k & 1:
            res = point_add(res, curr, a, p)
        curr = point_double(curr, a, p)
        k >>= 1
    return res

curves = [
    {"id": 1, "p": 4001, "a": 1, "b": 27, "r": 4019},
    {"id": 2, "p": 8009, "a": 1, "b": 77, "r": 7919},
    {"id": 3, "p": 12007, "a": 1, "b": 28, "r": 12043},
    {"id": 4, "p": 16001, "a": 1, "b": 26, "r": 15859}
]

results = []

for c in curves:
    p = c["p"]
    a = c["a"]
    b = c["b"]
    r = c["r"]
    m = int(math.isqrt(r))
    
    P_i = None
    x0 = 0
    while P_i is None and x0 < p:
        rhs = (x0*x0*x0 + a*x0 + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            if 0 < y < p / 2:
                P_i = (x0, y)
                break
            elif 0 < (p - y) < p / 2:
                P_i = (x0, (p - y) % p)
                break
        x0 += 1
        
    assert scalar_mult(r, P_i, a, p) is None
    
    d_to_x = {}
    x_to_d = {}
    pt = None
    for d in range(r):
        if d == 0:
            pt = None
        elif d == 1:
            pt = P_i
        else:
            pt = point_add(pt, P_i, a, p)
        if pt is not None:
            x = pt[0]
            d_to_x[d] = x
            x_to_d[x] = min(d, r - d)
            
    dbl_x = []
    seen = set()
    j = 0
    while len(dbl_x) < m:
        d = pow(2, j, r)
        x = d_to_x.get(d)
        if x is not None and x not in seen:
            seen.add(x)
            dbl_x.append(x)
        j += 1
        if j > 10 * m:
            break
            
    int_x = []
    x_val = 0
    while len(int_x) < m and x_val < p:
        rhs = (x_val*x_val*x_val + a*x_val + b) % p
        if sqrt_mod(rhs, p) is not None:
            int_x.append(x_val)
        x_val += 1
        
    def count_3term(x_list):
        sorted_x = sorted(x_list)
        x_to_d_map = {x: x_to_d[x] for x in x_list}
        count = 0
        n_items = len(sorted_x)
        for i in range(n_items):
            x1 = sorted_x[i]
            d1 = x_to_d_map[x1]
            for j in range(i + 1, n_items):
                x2 = sorted_x[j]
                d2 = x_to_d_map[x2]
                for k in range(j + 1, n_items):
                    x3 = sorted_x[k]
                    d3 = x_to_d_map[x3]
                    s = {d1 + d2 + d3, d1 + d2 - d3, d1 - d2 + d3, d1 - d2 - d3}
                    if any(val % r == 0 for val in s):
                        count += 1
        return count

    C_dbl = count_3term(dbl_x)
    C_int = count_3term(int_x)
    
    rng = random.Random(202630 + c["id"])
    all_d_pool = list(range(1, (r + 1) // 2))
    
    rand_counts = []
    for t in range(30):
        chosen_d = rng.sample(all_d_pool, m)
        rand_x = [d_to_x[d] for d in chosen_d]
        rand_counts.append(count_3term(rand_x))
        
    mu = sum(rand_counts) / 30.0
    variance = sum((x - mu)**2 for x in rand_counts) / 29.0
    sigma = math.sqrt(variance) if variance > 0 else 1e-9
    z_dbl = (C_dbl - mu) / sigma
    z_int = (C_int - mu) / sigma
    
    results.append({
        "curve": c["id"],
        "p": p,
        "r": r,
        "m": m,
        "C_dbl": C_dbl,
        "mu_rand": round(mu, 2),
        "z_dbl": round(z_dbl, 2)
    })

print(json.dumps({"status": "completed", "results": results}))
