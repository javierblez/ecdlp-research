#!/usr/bin/env python3
"""Verify 50 mu_3 orbits in the Eisenstein lattice, including secp256k1 GLV vectors."""


def norm(a, b):
    return a * a - a * b + b * b


def mul_w(a, b):
    return (-b, a - b)


def main():
    vectors = [
        (0x3086D221A7D46BCDE86C90E49284EB15, -0xE4437ED6010E88286F547FA90ABFE4C3),
        (0x114CA50F7A8E2F3F657C1108D9D44CFD8, 0x3086D221A7D46BCDE86C90E49284EB15),
    ]
    vectors += [(i * 37 - 19, -i * 29 + 13) for i in range(1, 49)]
    if len(vectors) != 50:
        raise SystemExit("expected 50 vectors")
    for a, b in vectors:
        n0 = norm(a, b)
        p = (a, b)
        for _ in range(3):
            p = mul_w(*p)
            if norm(*p) != n0:
                raise SystemExit("norm changed on a mu_3 orbit")
        if p != (a, b):
            raise SystemExit("mu_3 orbit did not return after 3 steps")
    print('{"ok": true, "orbits": 50}')


if __name__ == "__main__":
    main()
