import sys
import json
import random
import math

def is_prime(n):
    if n < 2: return False
    if n in (2, 3): return True
    if n % 2 == 0 or n % 3 == 0: return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23]:
        if a >= n: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1: break
        else:
            return False
    return True

def get_prime_order_curves():
    curves = []
    for p in range(1009, 4001):
        if not is_prime(p): continue
        for a in [0, 2, 3]:
            for b in range(1, p):
                pts = []
                for x in range(p):
                    val = (x*x*x + a*x + b) % p
                    if val == 0:
                        pts.append((x, 0))
                    elif pow(val, (p-1)//2, p) == 1:
                        for y in range(1, p):
                            if (y*y) % p == val:
                                pts.append((x, y))
                                pts.append((x, p - y))
                                break
                r = len(pts) + 1
                if is_prime(r):
                    P = pts[0]
                    inv = pow(4*a*a*a + 27*b*b, p-2, p) if (4*a*a*a + 27*b*b)%p != 0 else 0
                    j_val = (1728 * 4 * a * a * a * inv) % p
                    is_j0 = (a == 0)
                    is_general = (a != 0 and j_val != 1728)
                    
                    if is_general and len([c for c in curves if c['general']]) < 3:
                        curves.append({'p': p, 'a': a, 'b': b, 'r': r, 'pts': pts, 'general': True})
                    elif is_j0 and len([c for c in curves if not c['general']]) < 3:
                        curves.append({'p': p, 'a': a, 'b': b, 'r': r, 'pts': pts, 'general': False})
                if len(curves) >= 6:
                    break
            if len(curves) >= 6:
                break
        if len(curves) >= 6:
            break
    return curves

def add_points(P1, P2, a, p):
    if P1 is None: return P2
    if P2 is None: return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P1 == P2:
        if y1 == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        if x1 == x2: return None
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def neg_point(P, p):
    if P is None: return None
    return (P[0], (p - P[1]) % p)

def main():
    curves = get_prime_order_curves()
    if len(curves) < 6:
        print(json.dumps({'ok': False, 'error': 'Not enough curves'}))
        sys.exit(1)

    results = []
    for idx, c in enumerate(curves):
        p = c['p']
        a = c['a']
        b = c['b']
        r = c['r']
        pts = c['pts']
        
        x_map = {}
        for pt in pts:
            x = pt[0]
            if x not in x_map: x_map[x] = []
            x_map[x].append(pt)
            
        sorted_x = sorted(x_map.keys())
        
        for k in [40, 80, 120]:
            if len(sorted_x) < k // 2:
                continue
            chosen_pts = []
            for x in sorted_x:
                if len(x_map[x]) >= 2:
                    for pt in x_map[x]:
                        chosen_pts.append(pt)
                    if len(chosen_pts) >= k:
                        break
            if len(chosen_pts) < k:
                continue
            F_B = chosen_pts[:k]
            
            sum_set = set()
            r_table = {}
            for u in F_B:
                for v in F_B:
                    su = add_points(u, v, a, p)
                    sum_set.add(su)
                    r_table[su] = r_table.get(su, 0) + 1
            
            E_FB = sum(val*val for val in r_table.values())
            doubling_FB = len(sum_set) / k
            
            rand_energies = []
            rand_doublings = []
            rng = random.Random(42 + idx * 100 + k)
            for _ in range(20):
                valid_xs = [x for x in sorted_x if len(x_map[x]) >= 2]
                if len(valid_xs) < k // 2:
                    break
                sample_xs = rng.sample(valid_xs, k // 2)
                S_rand = []
                for x in sample_xs:
                    S_rand.extend(x_map[x][:2])
                
                s_sum = set()
                s_r = {}
                for u in S_rand:
                    for v in S_rand:
                        su = add_points(u, v, a, p)
                        s_sum.add(su)
                        s_r[su] = s_r.get(su, 0) + 1
                e_rand = sum(val*val for val in s_r.values())
                rand_energies.append(e_rand)
                rand_doublings.append(len(s_sum) / k)
                
            mean_e_rand = sum(rand_energies) / len(rand_energies) if rand_energies else 1.0
            energy_ratio = E_FB / mean_e_rand
            
            P = pts[0]
            S_AP = []
            cur = None
            for j in range(1, k // 2 + 1):
                cur = add_points(cur, P, a, p)
                if cur is not None:
                    S_AP.append(cur)
                    S_AP.append(neg_point(cur, p))
            
            if len(S_AP) > 0:
                ap_sum = set()
                ap_r = {}
                for u in S_AP:
                    for v in S_AP:
                        su = add_points(u, v, a, p)
                        ap_sum.add(su)
                        ap_r[su] = ap_r.get(su, 0) + 1
                E_AP = sum(val*val for val in ap_r.values())
                ap_ratio = E_AP / mean_e_rand
            else:
                E_AP = 0
                ap_ratio = 0.0
                
            results.append({
                'curve': idx,
                'p': p,
                'general': c['general'],
                'k': k,
                'E_FB': E_FB,
                'mean_E_rand': mean_e_rand,
                'energy_ratio': energy_ratio,
                'doubling_FB': doubling_FB,
                'E_AP': E_AP,
                'ap_ratio': ap_ratio
            })

    print(json.dumps({'ok': True, 'results_count': len(results)}))

if __name__ == '__main__':
    main()
