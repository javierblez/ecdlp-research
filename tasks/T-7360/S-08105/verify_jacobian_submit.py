#!/usr/bin/env python3
# T-7360: a=0 Jacobian doubling + mixed (madd-2007-bl) / general (add-2007-bl) addition vs affine EC arithmetic
# on secp256k1 (b=7), BN254 (b=3), BLS12-381 (b=4). Stdlib only; writes results.json; last stdout line is JSON.
import hashlib, json, math, os, random, sys
CURVES = [
 {"name": "secp256k1", "b": 7, "h": 1,
  "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
  "n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
  "Gx": 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
  "Gy": 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8},
 {"name": "BN254", "b": 3, "h": 1,
  "p": 21888242871839275222246405745257275088696311157297823662689037894645226208583,
  "n": 21888242871839275222246405745257275088548364400416034343698204186575808495617,
  "Gx": 1, "Gy": 2},
 {"name": "BLS12-381", "b": 4, "h": 0x396C8C005555E1568C00AAAB0000AAAB,
  "p": 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB,
  "n": 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001,
  "Gx": 0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
  "Gy": 0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1},
]
def on_curve(P, p, b):
    if P is None: return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0
def aff_double(P, p):
    if P is None: return None
    x, y = P
    if y % p == 0: return None
    lam = (3 * x * x) % p * pow((2 * y) % p, p - 2, p) % p
    x3 = (lam * lam - 2 * x) % p
    return (x3, (lam * (x - x3) - y) % p)
def aff_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        return aff_double(P, p)
    lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)
def aff_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)
def jac_to_affine(J, p):
    if J is None: return None
    X, Y, Z = J[0] % p, J[1] % p, J[2] % p
    if Z == 0: return None
    zi = pow(Z, p - 2, p); zi2 = zi * zi % p; zi3 = zi2 * zi % p
    return (X * zi2 % p, Y * zi3 % p)
def jac_from_affine(P):
    return None if P is None else (P[0], P[1], 1)
def jac_scale(J, lam, p):
    if J is None: return None
    X, Y, Z = J; l2 = lam * lam % p; l3 = l2 * lam % p
    return (X * l2 % p, Y * l3 % p, Z * lam % p)
def jac_double(J, p):
    # M=3X^2, S=4XY^2, T=8Y^4, X3=M^2-2S, Y3=M(S-X3)-T, Z3=2YZ
    if J is None: return None
    X, Y, Z = J[0] % p, J[1] % p, J[2] % p
    if Z == 0 or Y == 0: return None
    M = 3 * X * X % p; Y2 = Y * Y % p; S = 4 * X * Y2 % p; T = 8 * Y2 * Y2 % p
    X3 = (M * M - 2 * S) % p
    return (X3, (M * (S - X3) - T) % p, 2 * Y * Z % p)
def jac_add_mixed(J1, P2, p):
    # madd-2007-bl: Jacobian J1 + affine P2
    if J1 is None: return jac_from_affine(P2)
    if P2 is None: return J1
    X1, Y1, Z1 = J1[0] % p, J1[1] % p, J1[2] % p
    if Z1 == 0: return jac_from_affine(P2)
    x2, y2 = P2[0] % p, P2[1] % p
    Z1Z1 = Z1 * Z1 % p; U2 = x2 * Z1Z1 % p; S2 = y2 * Z1 % p * Z1Z1 % p
    H = (U2 - X1) % p; r = (2 * (S2 - Y1)) % p
    if H == 0:
        return jac_double(J1, p) if r == 0 else None
    HH = H * H % p; I = 4 * HH % p; J = H * I % p; V = X1 * I % p
    X3 = (r * r - J - 2 * V) % p
    return (X3, (r * (V - X3) - 2 * Y1 * J) % p, ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % p)
def jac_add_general(J1, J2, p):
    # add-2007-bl: Jacobian J1 + Jacobian J2
    if J1 is None: return J2
    if J2 is None: return J1
    X1, Y1, Z1 = J1[0] % p, J1[1] % p, J1[2] % p
    X2, Y2, Z2 = J2[0] % p, J2[1] % p, J2[2] % p
    if Z1 == 0: return J2
    if Z2 == 0: return J1
    Z1Z1 = Z1 * Z1 % p; Z2Z2 = Z2 * Z2 % p
    U1 = X1 * Z2Z2 % p; U2 = X2 * Z1Z1 % p
    S1 = Y1 * Z2 % p * Z2Z2 % p; S2 = Y2 * Z1 % p * Z1Z1 % p
    H = (U2 - U1) % p; r = (2 * (S2 - S1)) % p
    if H == 0:
        return jac_double(J1, p) if r == 0 else None
    I = 4 * H * H % p; J = H * I % p; V = U1 * I % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * S1 * J) % p
    Z3 = ((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) % p * H % p
    return (X3, Y3, Z3)
def jac_mul(k, J, p):
    R = None; B = J
    while k:
        if k & 1: R = jac_add_general(R, B, p)
        B = jac_double(B, p); k >>= 1
    return R
def random_point(rng, p, b):
    # p = 3 mod 4 => sqrt = rhs^((p+1)/4)
    while True:
        x = rng.randrange(0, p); rhs = (x * x % p * x + b) % p
        if rhs == 0: return (x, 0)
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p); assert y * y % p == rhs
            return (x, y)
def run_curve(idx, cv, rng):
    p, b, n = cv["p"], cv["b"], cv["n"]; G = (cv["Gx"], cv["Gy"])
    assert p % 4 == 3 and on_curve(G, p, b)
    assert jac_to_affine(jac_mul(n, jac_from_affine(G), p), p) is None, "n*G != O"
    root = math.isqrt(p)
    assert abs(n * cv["h"] - (p + 1)) <= 2 * root + 2, "#E = n*h outside Hasse interval"
    N = 200; dbl_ok = mix_ok = gen_ok = 0
    for _ in range(N):
        P1 = random_point(rng, p, b); assert on_curve(P1, p, b)
        J1 = jac_scale(jac_from_affine(P1), rng.randrange(1, p), p)
        if jac_to_affine(jac_double(J1, p), p) == aff_double(P1, p): dbl_ok += 1
    for _ in range(N):
        P1 = random_point(rng, p, b); P2 = random_point(rng, p, b)
        J1 = jac_scale(jac_from_affine(P1), rng.randrange(1, p), p)
        if jac_to_affine(jac_add_mixed(J1, P2, p), p) == aff_add(P1, P2, p): mix_ok += 1
    for _ in range(N):
        P1 = random_point(rng, p, b); P2 = random_point(rng, p, b)
        J1 = jac_scale(jac_from_affine(P1), rng.randrange(1, p), p)
        J2 = jac_scale(jac_from_affine(P2), rng.randrange(1, p), p)
        if jac_to_affine(jac_add_general(J1, J2, p), p) == aff_add(P1, P2, p): gen_ok += 1
    assert dbl_ok == mix_ok == gen_ok == N
    P = random_point(rng, p, b); assert P is not None
    JP = jac_scale(jac_from_affine(P), rng.randrange(2, p), p)
    negP = aff_neg(P, p)
    Jneg = jac_scale(jac_from_affine(negP), rng.randrange(2, p), p)
    edges = [
        ("double_O", jac_double(None, p), None),
        ("double_aff", jac_to_affine(jac_double(jac_from_affine(P), p), p), aff_double(P, p)),
        ("double_scaled", jac_to_affine(jac_double(JP, p), p), aff_double(P, p)),
        ("mixed_O_aff", jac_to_affine(jac_add_mixed(None, P, p), p), P),
        ("mixed_J_O", jac_to_affine(jac_add_mixed(JP, None, p), p), P),
        ("mixed_scaled", jac_to_affine(jac_add_mixed(JP, P, p), p), aff_double(P, p)),
        ("mixed_inverse", jac_to_affine(jac_add_mixed(JP, negP, p), p), None),
        ("general_O", jac_to_affine(jac_add_general(None, JP, p), p), P),
        ("general_J_O", jac_to_affine(jac_add_general(JP, None, p), p), P),
        ("general_scaled_self", jac_to_affine(jac_add_general(JP, jac_scale(jac_from_affine(P), rng.randrange(2, p), p), p), p), aff_double(P, p)),
        ("general_inverse", jac_to_affine(jac_add_general(JP, Jneg, p), p), None),
    ]
    edges_ok = sum(1 for _, got, exp in edges if got == exp); assert edges_ok == len(edges)
    return {"index": idx, "name": cv["name"], "b": b, "h": cv["h"], "p_bits": p.bit_length(),
            "p_mod_4": p % 4, "n_bits": n.bit_length(), "generator_on_curve": True,
            "nG_is_O": True, "n_times_h_in_hasse": True,
            "doublings": {"checked": N, "ok": dbl_ok}, "mixed_additions": {"checked": N, "ok": mix_ok},
            "general_additions": {"checked": N, "ok": gen_ok},
            "edge_cases": {"checked": len(edges), "ok": edges_ok, "names": [e[0] for e in edges]}}
def main():
    out = {"task": "T-7360", "curve_model": "E: y^2 = x^3 + b (a = 0); Jacobian Y^2 = X^3 + b Z^6",
           "jacobian_doubling": "M=3X^2, S=4XY^2, T=8Y^4, X3=M^2-2S, Y3=M(S-X3)-T, Z3=2YZ",
           "addition_formulas": {"mixed": "madd-2007-bl", "general": "add-2007-bl"},
           "rng_seed": 20261223, "curves": []}
    for idx, cv in enumerate(CURVES):
        row = run_curve(idx, cv, random.Random(20261223 + idx)); out["curves"].append(row)
        print("curve %d %s: doublings %d/%d, mixed %d/%d, general %d/%d, edges %d/%d" % (
            idx + 1, cv["name"], row["doublings"]["ok"], row["doublings"]["checked"],
            row["mixed_additions"]["ok"], row["mixed_additions"]["checked"],
            row["general_additions"]["ok"], row["general_additions"]["checked"],
            row["edge_cases"]["ok"], row["edge_cases"]["checked"]), flush=True)
    tot = {k: sum(c[k]["ok"] for c in out["curves"]) for k in ("doublings", "mixed_additions", "general_additions")}
    out["summary"] = {"curves": len(out["curves"]),
        "random_doublings_ok": tot["doublings"], "random_doublings_total": 200 * len(out["curves"]),
        "random_mixed_additions_ok": tot["mixed_additions"], "random_mixed_additions_total": 200 * len(out["curves"]),
        "random_general_additions_ok": tot["general_additions"], "random_general_additions_total": 200 * len(out["curves"]),
        "random_ops_total": 600 * len(out["curves"]), "random_ops_ok": sum(tot.values()),
        "all_ok": sum(tot.values()) == 600 * len(out["curves"]),
        "edge_cases_ok": sum(c["edge_cases"]["ok"] for c in out["curves"]),
        "edge_cases_total": sum(c["edge_cases"]["checked"] for c in out["curves"]), "stdlib_only": True}
    outpath = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    raw = json.dumps(out, indent=1).encode("utf-8")
    with open(outpath, "wb") as f: f.write(raw)
    final = dict(out["summary"]); final["results_json_sha256"] = hashlib.sha256(raw).hexdigest()
    final["curves"] = [c["name"] for c in out["curves"]]
    print(json.dumps(final, sort_keys=True), flush=True)
    return 0
if __name__ == "__main__":
    sys.exit(main())
