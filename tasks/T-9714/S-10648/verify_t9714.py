#!/usr/bin/env python3
# T-9714 / R1081 Step 3: finite-field check of negation-equivariance and discriminant scaling.
# Pure stdlib. Deterministic. Prints flat ECDLP_RESULT_JSON on the final stdout line.

import json
import random


class F:
    """Exact prime field F_p (Lean total-division convention: inv(0) = 0)."""

    def __init__(self, p: int):
        self.p = p

    def norm(self, x: int) -> int:
        return x % self.p

    def add(self, x: int, y: int) -> int:
        return (x + y) % self.p

    def sub(self, x: int, y: int) -> int:
        return (x - y) % self.p

    def mul(self, x: int, y: int) -> int:
        return (x * y) % self.p

    def neg(self, x: int) -> int:
        return (-x) % self.p

    def inv(self, x: int) -> int:
        x = x % self.p
        if x == 0:
            return 0
        return pow(x, self.p - 2, self.p)

    def div(self, x: int, y: int) -> int:
        return self.mul(x % self.p, self.inv(y % self.p))

    def pow(self, x: int, n: int) -> int:
        return pow(x % self.p, n, self.p)


def montA(f: F, a: int, d: int) -> int:
    return f.div(f.mul(2, f.add(a, d)), f.sub(a, d))


def montB(f: F, a: int, d: int) -> int:
    return f.div(4, f.sub(a, d))


def edToMontY(f: F, a: int, d: int, u: int, v: int) -> int:
    return f.div(f.add(1, v), f.mul(f.sub(1, v), u))


def montToEdU(f: F, x: int, y: int) -> int:
    return f.div(x, y)


def check(f: F, trials: int, seed: int) -> tuple[int, int]:
    rng = random.Random(seed)
    p = f.p
    checked = 0
    violations = 0
    four = 4 % p
    for _ in range(trials):
        u = rng.randrange(p)
        v = rng.randrange(p)
        x = rng.randrange(p)
        y = rng.randrange(p)
        # edToMontY(-u, v) == -edToMontY(u, v)   [Edwards negation -(u,v)=(-u,v)]
        checked += 1
        if edToMontY(f, 0, 0, f.neg(u), v) != f.neg(edToMontY(f, 0, 0, u, v)):
            violations += 1
        # montToEdU(x, -y) == -montToEdU(x, y)   [Montgomery negation -(x,y)=(x,-y)]
        checked += 1
        if montToEdU(f, x, f.neg(y)) != f.neg(montToEdU(f, x, y)):
            violations += 1
        # discriminant identities for random a != d
        a = rng.randrange(p)
        d = rng.randrange(p)
        if a == d:
            d = (d + 1) % p
        A = montA(f, a, d)
        B = montB(f, a, d)
        aminusd = f.sub(a, d)
        checked += 1
        if f.sub(f.pow(A, 2), four) != f.div(f.mul(f.mul(16, a), d), f.pow(aminusd, 2)):
            violations += 1
        checked += 1
        if f.mul(B, f.sub(f.pow(A, 2), four)) != f.div(
            f.mul(f.mul(64, a), d), f.pow(aminusd, 3)
        ):
            violations += 1
    return checked, violations


def main() -> None:
    total_checked = 0
    total_violations = 0
    curves = []
    p25519 = (1 << 255) - 19  # Curve25519 / Ed25519 prime
    cases = [("Curve25519/Ed25519 p=2^255-19", p25519, 400, 9714)]
    cases += [(f"prime F_{p}", p, 300, 10000 + p) for p in (23, 29, 31, 101, 1009, 2003, 4001)]
    for label, p, trials, seed in cases:
        checked, violations = check(F(p), trials, seed)
        total_checked += checked
        total_violations += violations
        curves.append(label)
        print(f"{label}: checked={checked} violations={violations}")
    ok = total_violations == 0
    out = {
        "task_id": "T-9714",
        "wave": "R1081",
        "step": 3,
        "theorem": "H3",
        "ok": ok,
        "violations": total_violations,
        "checks": total_checked,
        "curves": curves,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out))


if __name__ == "__main__":
    main()
