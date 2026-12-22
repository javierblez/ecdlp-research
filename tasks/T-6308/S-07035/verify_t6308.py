#!/usr/bin/env python3
"""Solve 25 synthetic ECDLP instances on y^2 = x^3 + 7 over F_1019 by Pohlig-Hellman and CRT."""

P = 1019
N = 1020
G = (5, 675)
FACTORS = (4, 3, 5, 17)


def egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def crt2(a1, m1, a2, m2):
    g, s, t = egcd(m1, m2)
    if g != 1:
        raise SystemExit("moduli are not coprime")
    # s*m1 + t*m2 = 1, matching crt_2mod_recon.
    x = a1 * (t * m2) + a2 * (s * m1)
    return x % (m1 * m2)


def add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p1 == p2:
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def mul(pt, scalar):
    result = None
    addend = pt
    k = scalar
    while k:
        if k & 1:
            result = add(result, addend)
        addend = add(addend, addend)
        k >>= 1
    return result


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - x * x * x - 7) % P == 0


def subgroup_log(base, target, order):
    cur = None
    for i in range(order):
        if cur == target:
            return i
        cur = add(cur, base)
    raise SystemExit("subgroup discrete log not found")


def pohlig_hellman(base, target):
    residues = []
    moduli = []
    for modulus in FACTORS:
        cofactor = N // modulus
        projected_base = mul(base, cofactor)
        projected_target = mul(target, cofactor)
        residues.append(subgroup_log(projected_base, projected_target, modulus))
        moduli.append(modulus)
    acc_a, acc_m = residues[0], moduli[0]
    for residue, modulus in zip(residues[1:], moduli[1:]):
        acc_a = crt2(acc_a, acc_m, residue, modulus)
        acc_m *= modulus
    return acc_a % N


def main():
    if not on_curve(G) or mul(G, N) is not None:
        raise SystemExit("generator check failed")
    if any(mul(G, N // q) is None for q in (2, 3, 5, 17)):
        raise SystemExit("generator does not have full order")
    solved = 0
    for i in range(25):
        secret = (37 * i + 11) % N
        if secret == 0:
            secret = 1
        target = mul(G, secret)
        recovered = pohlig_hellman(G, target)
        if recovered != secret or mul(G, recovered) != target:
            raise SystemExit("ECDLP solve failed")
        solved += 1
    print('{"ok": true, "solved": 25}')


if __name__ == "__main__":
    main()
