import random
import json
import math

def legendre(a, p):
    return pow(a, (p - 1) // 2, p)

def sqrt_mod(rhs, p):
    if rhs == 0:
        return 0
    if legendre(rhs, p) != 1:
        return None
    if p % 4 == 3:
        return pow(rhs, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    t = pow(rhs, q, p)
    R = pow(rhs, (q + 1) // 2, p)
    m = s
    while t != 1:
        i = 0
        zz = t
        while zz != 1:
            zz = (zz * zz) % p
            i += 1
        b_val = pow(2, m - i - 1, p)
        r_val = pow(c, b_val, p)
        c = (r_val * r_val) % p
        t = (t * c) % p
        R = (R * r_val) % p
        m = i
    return R

def add_points(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        if y1 == y2:
            if y1 == 0: return None
            lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
        else:
            return None
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

curves = [
    (1, 27, 4001, 4019),
    (1, 77, 8009, 7919),
    (1, 28, 12007, 12043),
    (1, 26, 16001, 15859)
]

results = []

for idx, (a, b, p, r) in enumerate(curves, 1):
    M = 2 * int(math.isqrt(r))
    target_x_count = M // 2
    
    all_points = []
    for x in range(p):
        rhs = (x**3 + a*x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            all_points.append((x, y))
            if y != 0:
                all_points.append((x, (p - y) % p))
                
    # F_int
    f_int_x = []
    for x in range(1, p):
        rhs = (x**3 + a*x + b) % p
        if sqrt_mod(rhs, p) is not None:
            f_int_x.append(x)
            if len(f_int_x) == target_x_count:
                break
    F_int = set()
    for x in f_int_x:
        y = sqrt_mod((x**3 + a*x + b) % p, p)
        F_int.add((x, y))
        if y != 0:
            F_int.add((x, (p - y) % p))
            
    # F_QR
    f_qr_x = []
    for x in range(1, p):
        if legendre(x, p) == 1:
            rhs = (x**3 + a*x + b) % p
            if sqrt_mod(rhs, p) is not None:
                f_qr_x.append(x)
                if len(f_qr_x) == target_x_count:
                    break
    F_QR = set()
    for x in f_qr_x:
        y = sqrt_mod((x**3 + a*x + b) % p, p)
        F_QR.add((x, y))
        if y != 0:
            F_QR.add((x, (p - y) % p))
            
    # Evaluation function for a factor base F
    def evaluate_FB(F):
        F_list = list(F)
        F_set = F
        # 2-sum hit rate over 2000 targets (fixed seed 42)
        rng_target = random.Random(42)
        non_zero_pts = [pt for pt in all_points]
        targets = [rng_target.choice(non_zero_pts) for _ in range(2000)]
        
        hits = 0
        for R in targets:
            found = False
            for P in F_list:
                negP = (P[0], (p - P[1]) % p)
                diff = add_points(R, negP, a, p)
                if diff in F_set:
                    found = True
                    break
            if found:
                hits += 1
        hit_rate = hits / 2000.0
        
        # 3-point relations P + Q + S = O <=> P + Q = -S
        # count unordered triples {P, Q, S} subset of F with P + Q + S = O
        three_count = 0
        n_F = len(F_list)
        for i in range(n_F):
            Pi = F_list[i]
            for j in range(i + 1, n_F):
                Pj = F_list[j]
                sum_ij = add_points(Pi, Pj, a, p)
                if sum_ij is not None:
                    neg_sum = (sum_ij[0], (p - sum_ij[1]) % p)
                    if neg_sum in F_set:
                        # find index of neg_sum in F_list to ensure k > j
                        # to be exact and avoid double counting, let's just check if neg_sum is in F_set and index(neg_sum) > j
                        pass
        
        # Cleaner 3-point loop: iterate i < j < k
        # Since M is ~120-250, M^3 / 6 is around 300k - 2.6M operations, very fast in Python
        triples = 0
        for i in range(n_F):
            Pi = F_list[i]
            for j in range(i + 1, n_F):
                Pj = F_list[j]
                sum_ij = add_points(Pi, Pj, a, p)
                if sum_ij is not None:
                    neg_sum = (sum_ij[0], (p - sum_ij[1]) % p)
                    if neg_sum in F_set:
                        # check if neg_sum corresponds to index k > j in F_list
                        # actually, to avoid index lookups, let's just use F_list index directly:
                        pass
                        
        # Let's do exact triple enumeration with index lookup
        F_indices = {pt: idx for idx, pt in enumerate(F_list)}
        triples_exact = 0
        for i in range(n_F):
            Pi = F_list[i]
            for j in range(i + 1, n_F):
                Pj = F_list[j]
                sum_ij = add_points(Pi, Pj, a, p)
                if sum_ij is not None:
                    neg_sum = (sum_ij[0], (p - sum_ij[1]) % p)
                    k = F_indices.get(neg_sum, -1)
                    if k > j:
                        triples_exact += 1
                        
        uniform_exp = (M**3) / (6 * r)
        norm_ratio = triples_exact / uniform_exp if uniform_exp > 0 else 0
        return hit_rate, triples_exact, norm_ratio

    res_int = evaluate_FB(F_int)
    res_qr = evaluate_FB(F_QR)
    
    # F_rand averaged over 5 seeds
    rand_hit_rates = []
    rand_norm_ratios = []
    valid_xs = list(set(pt[0] for pt in all_points))
    for seed in range(5):
        rng = random.Random(2026 + seed)
        rng.shuffle(valid_xs)
        chosen_xs = valid_xs[:target_x_count]
        F_rand = set()
        for x in chosen_xs:
            y = sqrt_mod((x**3 + a*x + b) % p, p)
            F_rand.add((x, y))
            if y != 0:
                F_rand.add((x, (p - y) % p))
        hr, tr, nr = evaluate_FB(F_rand)
        rand_hit_rates.append(hr)
        rand_norm_ratios.append(nr)
        
    results.append({
        "curve": idx,
        "p": p,
        "r": r,
        "M": M,
        "F_int": {"hit_rate": res_int[0], "triples": res_int[1], "norm_ratio": res_int[2]},
        "F_QR": {"hit_rate": res_qr[0], "triples": res_qr[1], "norm_ratio": res_qr[2]},
        "F_rand_avg": {"hit_rate": sum(rand_hit_rates)/5, "norm_ratio": sum(rand_norm_ratios)/5}
    })

print(json.dumps(results, indent=2))
