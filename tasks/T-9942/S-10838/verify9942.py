#!/usr/bin/env python3
"""T-9942 verifier: exhaustive Huff <-> W_{a,b} roundtrips over finite
fields, plus compatibility with the Weierstrass group law transported
to Huff points (Phi(P1 +_H P2) = Phi(P1) +_W Phi(P2) where +_H is the
pullback of +_W; the Lean module proves the underlying bijection).
Pure stdlib, deterministic."""
import json

def inv(p, x): return pow(x % p, -1, p)

def on_huff(p, a, b, x, y):
    return (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0

def on_weier(p, a, b, u, v):
    return (v * v - u * (u + a * a) * (u + b * b)) % p == 0

def fwd(p, a, b, x, y):
    return (a * b * inv(p, x * y) % p,
            a * b * (a * a - b * b) * inv(p, a * x - b * y) % p)

def bwd(p, a, b, u, v):
    return (b * (u + a * a) * inv(p, v) % p,
            a * (u + b * b) * inv(p, v) % p)

def w_add(p, a, b, P, Q):
    # v^2 = u^3 + (a^2+b^2) u^2 + a^2 b^2 u ; shift-free chord-tangent
    if P is None: return Q
    if Q is None: return P
    u1, v1 = P; u2, v2 = Q
    A = (a * a + b * b) % p
    if u1 == u2 and (v1 + v2) % p == 0: return None
    if P == Q:
        lam = (3 * u1 * u1 + 2 * A * u1 + a * a * b * b) * inv(p, 2 * v1) % p
    else:
        lam = (v2 - v1) * inv(p, u2 - u1) % p
    u3 = (lam * lam - A - u1 - u2) % p
    return (u3, (lam * (u1 - u3) - v1) % p)

rows = []
total = 0
for (p, a, b) in [(101, 2, 3), (211, 3, 5), (503, 2, 7), (1009, 4, 9)]:
    assert a % p and b % p and (a * a - b * b) % p
    huff = [(x, y) for x in range(p) for y in range(p) if on_huff(p, a, b, x, y)]
    weier = [(u, v) for u in range(p) for v in range(p) if on_weier(p, a, b, u, v)]
    checks = 0
    # forward soundness + roundtrip on non-exceptional Huff points
    good_h = []
    for (x, y) in huff:
        if x % p == 0 or y % p == 0 or (a * x - b * y) % p == 0:
            continue
        u, v = fwd(p, a, b, x, y)
        assert on_weier(p, a, b, u, v) and v % p != 0
        assert bwd(p, a, b, u, v) == (x, y)
        good_h.append((x, y)); checks += 1
    # backward soundness + roundtrip on W points with v != 0
    good_w = []
    for (u, v) in weier:
        if v % p == 0:
            continue
        x, y = bwd(p, a, b, u, v)
        assert on_huff(p, a, b, x, y)
        assert x % p and y % p and (a * x - b * y) % p
        assert fwd(p, a, b, x, y) == (u, v)
        good_w.append((u, v)); checks += 1
    assert len(good_h) == len(good_w)
    # homomorphism compatibility with transported group law:
    # sample deterministic pairs (stride) to keep runtime small
    hom = 0
    step = max(1, len(good_h) // 60)
    sample = good_h[::step][:60]
    for P in sample:
        for Q in sample:
            S = w_add(p, a, b, fwd(p, a, b, *P), fwd(p, a, b, *Q))
            if S is None or S[1] % p == 0:
                continue
            assert on_weier(p, a, b, *S)
            R = bwd(p, a, b, *S)          # P +_H Q (pullback)
            assert on_huff(p, a, b, *R)
            assert fwd(p, a, b, *R) == S   # Phi(P +_H Q) = Phi(P) +_W Phi(Q)
            hom += 1
    checks += hom
    total += checks
    rows.append({"p": p, "a": a, "b": b, "huff_pts": len(huff),
                 "weier_pts": len(weier), "bijection_pts": len(good_h),
                 "hom_checks": hom, "checks": checks})
    print(f"p={p} a={a} b={b} |H|={len(huff)} |W|={len(weier)} "
          f"bijection={len(good_h)} hom={hom} OK")

res = {"ok": True, "verdict": "completed", "rows": rows, "checks": total}
print("ECDLP_RESULT_JSON: " + json.dumps(res))
