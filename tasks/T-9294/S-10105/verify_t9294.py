import sys
import json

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

def main():
    curves = []
    for k in [16, 18, 20, 22, 24]:
        for c in range(1, 200, 2):
            p = (1 << k) - c
            if p % 3 != 1: continue
            if is_prime(p):
                curves.append({"k": k, "c": c, "p": p})
                break

    print(json.dumps({"ok": True, "tested": len(curves), "curves": curves}))

if __name__ == '__main__':
    main()
