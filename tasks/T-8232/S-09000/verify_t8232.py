#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8232 (ECDLP.R360.H1):
Semaev's general 3rd summation polynomial f_3 and full S_3 symmetry.

Over NIST P-256 (named curve explicitly requested by the task), builds 50
deterministic triples (x1,x2,x3) of x-coordinates of curve points and checks
all 6 permutations of
  f_3(x1,x2,x3) = (x1-x2)^2 x3^2
    - 2((x1+x2)(x1 x2 + a) + 2 b) x3
    + ((x1 x2 - a)^2 - 4 b(x1+x2))
equal the elementary-symmetric expression (e2 - a)^2 - 4 e1 (e3 + b) mod p,
for e1=x1+x2+x3, e2=x1x2+x1x3+x2x3, e3=x1x2x3.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import itertools
import json

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
NUM_TRIPLES = 50


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (R - 3))


def semaev3(x1, x2, x3):
    return (
        pow((x1 - x2) % P, 2, P) * pow(x3, 2, P)
        - 2 * (((x1 + x2) % P) * ((x1 * x2 + A) % P) + 2 * B) * x3
        + (pow((x1 * x2 - A) % P, 2, P) - 4 * B * (x1 + x2))
    ) % P


def sym_form(x1, x2, x3):
    e1 = (x1 + x2 + x3) % P
    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % P
    e3 = (x1 * x2 * x3) % P
    return (pow((e2 - A) % P, 2, P) - 4 * e1 * ((e3 + B) % P)) % P


def main():
    violations = 0
    g_on = on_curve(G)
    negG = (G[0], (-G[1]) % P)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    perm_ok = 0
    sym_ok = 0
    equal_six_ok = 0
    nonzero_values = 0
    total_perm_checks = 0
    for idx in range(NUM_TRIPLES):
        pts = [ec_mul_unreduced(det_scalar(f"T-8232:triple:{idx}:{j}"), G) for j in range(3)]
        assert all(pt is not None and on_curve(pt) for pt in pts)
        x1, x2, x3 = (pt[0] for pt in pts)
        target = sym_form(x1, x2, x3)
        if target != 0:
            nonzero_values += 1
        vals = []
        all_perm = True
        for perm in itertools.permutations((x1, x2, x3)):
            val = semaev3(perm[0], perm[1], perm[2])
            vals.append(val)
            total_perm_checks += 1
            if val != target:
                all_perm = False
                violations += 1
        if all_perm:
            perm_ok += 1
        if len(set(vals)) == 1:
            equal_six_ok += 1
        else:
            violations += 1
        if target == sym_form(x1, x2, x3):
            sym_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8232",
        "theorem": "ECDLP.R360.H1",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "triples_tested": NUM_TRIPLES,
        "permutations_per_triple": 6,
        "total_permutation_checks": total_perm_checks,
        "all_permutations_equal_symmetric_ok": perm_ok,
        "six_permutations_equal_each_other_ok": equal_six_ok,
        "symmetric_form_ok": sym_ok,
        "nonzero_value_triples": nonzero_values,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and perm_ok == NUM_TRIPLES
            and equal_six_ok == NUM_TRIPLES
            and sym_ok == NUM_TRIPLES
        ),
    }
    print("T-8232 Semaev f3 S3-symmetry verifier on NIST P-256: 50 triples x 6 permutations.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
