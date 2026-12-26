#!/usr/bin/env python3
"""T-9566 census: j=0 curves E_b: y^2=x^3+b, p=1 mod 3, p<1200, all b.
Pure stdlib, deterministic seed 9566. Point counts via Legendre sums:
#E = p+1 + sum_x chi(x^3+b), computed for every b directly (no twist
class inheritance). Prints every prime-order curve (p,b,r)."""
import json, random
SEED = 9566
random.seed(SEED)

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def main():
    total = prime_order = hits = 0
    examples = []
    for p in range(7, 1200):
        if p % 3 != 1 or not is_prime(p):
            continue
        leg = [0] * p
        for y in range(1, p):
            leg[y * y % p] = 1
        for v in range(1, p):
            if leg[v] == 0:
                leg[v] = -1
        cnt = {}
        for x in range(p):
            c = pow(x, 3, p)
            cnt[c] = cnt.get(c, 0) + 1
        items = list(cnt.items())
        for b in range(1, p):
            total += 1
            r = p + 1 + sum(c * leg[(v + b) % p] for v, c in items)
            if is_prime(r):
                prime_order += 1
                print(f"prime-order p={p} b={b} r={r}")
                if (p * p + p + 1) % r == 0 and (p - 1) % r != 0:
                    hits += 1
                    examples.append([p, b, r])
    print(f"total j0 curves={total} prime-order={prime_order} k3 instances={hits}")
    print("m=1: t^2-t+1=p+1-t => p=t^2, contradicts p prime")
    print("m=3: (t+1)^2=3(p+1) => p=3w^2-1 = 2 mod 3, contradicts p=1 mod 3")
    print(json.dumps({"ok": hits == 0, "seed": SEED, "total_j0_curves": total,
                      "prime_order_curves": prime_order,
                      "embedding_degree_3_instances": hits,
                      "examples": examples[:10]}))

if __name__ == "__main__":
    main()
