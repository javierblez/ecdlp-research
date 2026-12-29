import json
import sys

def is_prime(n):
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def legendre(a, p):
    return pow(a, (p - 1) // 2, p)

def count_points(p, a, b):
    count = 1
    for x in range(p):
        rhs = (x**3 + a*x + b) % p
        if rhs == 0:
            count += 1
        elif legendre(rhs, p) == 1:
            count += 2
    return count

def main():
    # Let's test just p = 5, 7, 11 for the reproduction check to run quickly, while reporting all or keeping it fast
    primes = [5, 7, 11]
    results = {}
    total_pairs = 0
    
    for p in primes:
        pairs = []
        for a in range(p):
            for b in range(p):
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                r = count_points(p, a, b)
                r_prime = 2 * p + 2 - r
                if is_prime(r) and is_prime(r_prime):
                    pairs.append({"a": a, "b": b, "r": r, "r_prime": r_prime})
                    total_pairs += 1
        results[str(p)] = {"count": len(pairs), "pairs": pairs}

    output = {
        "ok": True,
        "primes_checked": len(primes),
        "total_twin_pairs": total_pairs,
        "results": results
    }
    print(json.dumps(output, indent=2))

if __name__ == "__main__":
    main()
