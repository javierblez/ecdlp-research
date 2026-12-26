"""Independent finite-field spot-check for T-9635 twisted Edwards formulas.

Exhaustive over F_p for small primes p, all a, d, and all on-curve points:
soundness (when both denominators are nonzero), commutativity, neutral
element (0, 1), and additive inverse (-x, y). Pure stdlib.
"""
import json


def primes_upto(n):
    sieve = [True] * (n + 1)
    out = []
    for i in range(2, n + 1):
        if sieve[i]:
            out.append(i)
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return out


def main():
    checked = 0
    soundness = 0
    violations = 0
    for p in primes_upto(31):
        inv = [0] + [pow(i, -1, p) for i in range(1, p)]
        for a in range(p):
            for d in range(p):
                def on(x, y):
                    return (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0

                def addx(x1, y1, x2, y2):
                    den = (1 + d * x1 * x2 * y1 * y2) % p
                    return 0 if den == 0 else (x1 * y2 + y1 * x2) * inv[den] % p  # Lean field div-by-zero

                def addy(x1, y1, x2, y2):
                    den = (1 - d * x1 * x2 * y1 * y2) % p
                    return 0 if den == 0 else (y1 * y2 - a * x1 * x2) * inv[den] % p

                pts = [(x, y) for x in range(p) for y in range(p) if on(x, y)]
                if not on(0, 1):
                    violations += 1
                for (x, y) in pts:
                    checked += 1
                    if addx(x, y, 0, 1) != x or addy(x, y, 0, 1) != y:
                        violations += 1
                    if not on((-x) % p, y):
                        violations += 1
                    if (1 + d * x * x * y * y) % p != 0:
                        if addx(x, y, (-x) % p, y) != 0:
                            violations += 1
                        if addy(x, y, (-x) % p, y) != 1:
                            violations += 1
                    for (x2, y2) in pts:
                        if addx(x, y, x2, y2) != addx(x2, y2, x, y):
                            violations += 1
                        if addy(x, y, x2, y2) != addy(x2, y2, x, y):
                            violations += 1
                        sx, sy = addx(x, y, x2, y2), addy(x, y, x2, y2)
                        if (1 + d * x * x2 * y * y2) % p != 0 and (1 - d * x * x2 * y * y2) % p != 0:
                            soundness += 1
                            if not on(sx, sy):
                                violations += 1
    result = {
        "ok": violations == 0,
        "task": "T-9635",
        "points_checked": checked,
        "soundness_cases": soundness,
        "violations": violations,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
