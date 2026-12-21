#!/usr/bin/env python3
def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31):
        if n == q: return True
        if n % q == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11):
        if a >= n: continue
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = (x*x) % n
            if x == n-1: break
        else: return False
    return True

def main():
    primes = []
    p = 1009
    while len(primes) < 10:
        if p % 3 == 1 and is_prime(p): primes.append(p)
        p += 2
    for p in primes:
        n1 = 1 + sum(1 if (x**3+1)%p==0 else (2 if pow((x**3+1)%p,(p-1)//2,p)==1 else 0) for x in range(p))
        t = p + 1 - n1
        assert (4 * p - t * t) % 3 == 0
        s = int(round(((4 * p - t * t) // 3) ** 0.5))
        assert t * t - 4 * p == -3 * s * s
        # Verify Lucas trace recurrence t_k for k = 1..6 and #E(F_p) | #E(F_{p^k})
        ts = [2, t]
        for k in range(2, 7):
            ts.append(t * ts[-1] - p * ts[-2])
            nk = p ** k + 1 - ts[k]
            assert nk % n1 == 0
    print("PASS: R126.3 verified j=0 CM Frobenius discriminant t^2-4p=-3s^2 & Lucas trace divisibility #E(F_p)|#E(F_{p^k}) for k=1..6 across 10 curves")

if __name__ == "__main__":
    main()
