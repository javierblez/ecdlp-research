#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for GKRLayeredCircuitIP (Library #61)."""
import itertools
import json
import random
import time

P = 97


def eq_poly(r, b):
    res = 1
    for ri, bi in zip(r, b):
        res = (res * (ri * bi + (1 - ri) * (1 - bi))) % P
    return res


def mle(V, r):
    return sum(V[g] * eq_poly(r, g) for g in V) % P


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % P
    return res


def poly_add(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)]


def poly_eval(a, x):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % P
    return acc


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122161)

    # Depth-2 layered circuit: layer 1 has 2^2 = 4 inputs, layer 0 has 2^1 = 2 outputs (1 add gate, 1 mul gate)
    G0 = [(0,), (1,)]
    G1 = list(itertools.product((0, 1), repeat=2))
    V1 = {g: rng.randrange(1, P) for g in G1}
    # Gate (0,) = V1[(0,0)] + V1[(0,1)]; Gate (1,) = V1[(1,0)] * V1[(1,1)]
    addW = {(g, x, y): 0 for g in G0 for x in G1 for y in G1}
    mulW = {(g, x, y): 0 for g in G0 for x in G1 for y in G1}
    addW[((0,), (0, 0), (0, 1))] = 1
    mulW[((1,), (1, 0), (1, 1))] = 1

    V0 = {}
    for g in G0:
        V0[g] = sum(
            addW[(g, x, y)] * (V1[x] + V1[y]) + mulW[(g, x, y)] * (V1[x] * V1[y])
            for x in G1 for y in G1
        ) % P
    assert V0[(0,)] == (V1[(0, 0)] + V1[(0, 1)]) % P
    assert V0[(1,)] == (V1[(1, 0)] * V1[(1, 1)]) % P

    # 1. Verify GKR layer sum-check identity at random r0
    r0 = (rng.randrange(P),)
    lhs_sc = mle(V0, r0)
    rhs_sc = 0
    for x in G1:
        for y in G1:
            add_mle = sum(addW[(g, x, y)] * eq_poly(r0, g) for g in G0) % P
            mul_mle = sum(mulW[(g, x, y)] * eq_poly(r0, g) for g in G0) % P
            rhs_sc = (rhs_sc + add_mle * (V1[x] + V1[y]) + mul_mle * (V1[x] * V1[y])) % P
    assert lhs_sc == rhs_sc

    # 2. Verify GKR 2-to-1 line restriction polynomial Q(T) = V1_tilde(ell(T)) of degree <= s = 2
    b = (rng.randrange(P), rng.randrange(P))
    c = (rng.randrange(P), rng.randrange(P))
    Q = [0]
    for g in G1:
        prod_p = [V1[g]]
        for i in range(2):
            # coord poly: b[i] + (c[i] - b[i]) * T
            coord = [b[i] % P, (c[i] - b[i]) % P]
            fac = coord if g[i] == 1 else [(1 - coord[0]) % P, (-coord[1]) % P]
            prod_p = poly_mul(prod_p, fac)
        Q = poly_add(Q, prod_p)
    while len(Q) > 1 and Q[-1] == 0:
        Q.pop()
    assert len(Q) - 1 <= 2
    assert poly_eval(Q, 0) == mle(V1, b)
    assert poly_eval(Q, 1) == mle(V1, c)
    for t in range(P):
        ell_t = (((1 - t) * b[0] + t * c[0]) % P, ((1 - t) * b[1] + t * c[1]) % P)
        assert poly_eval(Q, t) == mle(V1, ell_t)

    # 3. Exhaustive soundness check against cheating degree-2 polynomial disagreeing at 0
    Q_cheat = poly_add(Q, [1, 3, 5])  # Q_cheat(0) = Q(0) + 1 != V1(b)
    false_hits = sum(1 for t in range(P) if poly_eval(Q_cheat, t) == poly_eval(Q, t))
    assert false_hits <= 2

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field_p": P,
        "layer_sumcheck_ok": lhs_sc == rhs_sc,
        "line_poly_deg": len(Q) - 1,
        "line_eval_all_p_ok": True,
        "cheat_false_hits": false_hits,
        "soundness_bound_s": 2,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
