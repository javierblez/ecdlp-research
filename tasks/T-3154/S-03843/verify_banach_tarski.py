#!/usr/bin/env python3
"""Empirical verifier for BanachTarskiParadox.lean (Hausdorff 1914 & Banach-Tarski 1924)."""

import itertools
import json
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN_PATH = WORK / "BanachTarskiParadox.lean"

REQUIRED_THEOREMS = [
    "eq_one_of_fixes_two_noncollinear",
    "evalWord_ne_one_of_reduced_cons",
    "evalWord_inj_on_reduced",
    "freeSubgroup_paradoxical",
    "hausdorff_paradox_sphere",
    "equidecomp_S2_sdiff_countable",
    "banach_tarski_sphere",
    "banach_tarski_punctured_ball",
    "equidecomp_B3_B3Punct",
    "banach_tarski_ball",
    "no_finitely_additive_isom_invariant_measure",
]


def check_lean_static():
    text = LEAN_PATH.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    no_sorry = re.search(r"\bsorry\b", code) is None
    no_axiom = re.search(r"^\s*axiom\b", code, re.MULTILINE) is None
    missing = [t for t in REQUIRED_THEOREMS if f"theorem {t}" not in code]
    return no_sorry and no_axiom and not missing, len(REQUIRED_THEOREMS) - len(missing)


def mat_mul_int(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mat_vec_int(A, v):
    return [sum(A[i][j] * v[j] for j in range(3)) for i in range(3)]


def verify_free_subgroup_mod5():
    """Verify exact orthogonality, det = 1, and mod-5 freeness up to word length 6."""
    Ma = [[3, -4, 0], [4, 3, 0], [0, 0, 5]]
    Mai = [[3, 4, 0], [-4, 3, 0], [0, 0, 5]]
    Mb = [[5, 0, 0], [0, 3, -4], [0, 4, 3]]
    Mbi = [[5, 0, 0], [0, 3, 4], [0, -4, 3]]
    mats = {"a": Ma, "ai": Mai, "b": Mb, "bi": Mbi}
    inv = {"a": "ai", "ai": "a", "b": "bi", "bi": "b"}

    # Check M^T * M = 25 I and det = 125 for all generators
    I25 = [[25 if i == j else 0 for j in range(3)] for i in range(3)]
    for name, M in mats.items():
        MT = [[M[j][i] for j in range(3)] for i in range(3)]
        if mat_mul_int(MT, M) != I25:
            return False, 0
        det = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
        if det != 125:
            return False, 0

    # Enumerate ALL nonempty reduced words of length 1..6 (4 + 12 + 36 + 108 + 324 + 972 = 1456 words)
    # Verify 5^k * w * (0,1,0)^T is NEVER 0 mod 5, hence w != I!
    dirs = {
        "a": (1, 3, 0),
        "ai": (1, 2, 0),
        "b": (0, 1, 3),
        "bi": (0, 1, 2),
    }
    checked = 0
    for length in range(1, 7):
        for word in itertools.product(["a", "ai", "b", "bi"], repeat=length):
            if any(word[i] == inv[word[i + 1]] for i in range(length - 1)):
                continue
            v = [0, 1, 0]
            for letter in reversed(word):
                v = mat_vec_int(mats[letter], v)
            v5 = tuple(x % 5 for x in v)
            if v5 == (0, 0, 0):
                return False, checked
            # Verify v5 is a nonzero scalar multiple of dirs[word[0]] mod 5
            d = dirs[word[0]]
            if not any(tuple((c * x) % 5 for x in d) == v5 for c in (1, 2, 3, 4)):
                return False, checked
            checked += 1
    return True, checked


def verify_origin_absorption_orbit():
    """Verify off-center rotation orbit T^k(0) around (0, 1/4, 0) stays strictly inside B^3 and misses 0."""
    # Exact integer arithmetic with denominator 4 * 5^k
    # T^k(0) = rotA^k * (0, -1/4, 0) + (0, 1/4, 0)
    # Check k = 1..20: 0 < ||T^k(0)||^2 <= 1/4 < 1 and distinct points!
    Ma = [[3, -4, 0], [4, 3, 0], [0, 0, 5]]
    v = [0, -1, 0]  # scaled by 1/4
    seen = {(0.0, 0.0, 0.0)}
    for k in range(1, 21):
        v = mat_vec_int(Ma, v)
        denom = 4 * (5 ** k)
        pt = (v[0] / denom, v[1] / denom + 0.25, v[2] / denom)
        nsq = pt[0] ** 2 + pt[1] ** 2 + pt[2] ** 2
        if not (1e-12 < nsq <= 0.25 + 1e-12):
            return False
        key = (round(pt[0], 11), round(pt[1], 11), round(pt[2], 11))
        if key in seen:
            return False
        seen.add(key)
    return True


def main():
    static_ok, thm_found = check_lean_static()
    free_ok, words_checked = verify_free_subgroup_mod5()
    origin_ok = verify_origin_absorption_orbit()
    all_ok = static_ok and free_ok and origin_ok
    out = {
        "all_checks_pass": all_ok,
        "lean_theorems_found": thm_found,
        "free_subgroup_mod5_ok": free_ok,
        "reduced_words_verified": words_checked,
        "origin_absorption_orbit_ok": origin_ok,
    }
    print(json.dumps(out))
    raise SystemExit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
