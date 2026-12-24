#!/usr/bin/env python3
"""Deterministic pure-stdlib check for T-7695 REPORT.md and its algebraic claims.

This script reads REPORT.md, checks presence of the required claim labels,
citations, scope statements, and relations to R970-R978 / T-0104, and then
independently checks the two modulo-r algebraic identities used in the report
on small prime orders. It uses no external code and no curve tables.
"""

import json
import pathlib


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_report():
    text = pathlib.Path("REPORT.md").read_text(encoding="utf-8")
    low = text.lower()
    checks = {
        "has_proved_label": "[proved" in low,
        "has_conditional_label": "[conditional" in low,
        "has_veyard_ggm_label": "[proved in ggm" in low,
        "cites_cheon_2006": "cheon" in low and "2006" in low,
        "cites_brown_gallant_2004": "brown" in low and "gallant" in low and "2004" in low,
        "states_no_square_aux_input": "[a^2]p" in low or "[n^2]p" in low,
        "states_no_small_factor_relation": "d1*a + d2" in low and "mod r" in low,
        "states_no_o_sqrt_r_claim": "no `o(sqrt(r))`" in low and "no gain" in low,
        "relates_r970_to_r978": all(tok in text for tok in ["R970", "R971", "R972", "R973", "R974", "R975", "R976", "R977", "R978"]),
        "relates_s02430": "S-02430" in text,
        "relates_t0104": "T-0104" in text,
        "removes_dl_equivalence_claim": "does not assert" in low,
        "keeps_general_d_conditional": "general-`d` tradeoff — [conditional]" in low,
    }
    return checks, text


def check_algebra():
    primes = [101, 131, 257, 1009]
    identity_cases = 0
    collision_cases = 0
    collision_sound = 0
    relation_cases = 0
    relation_sound = 0

    for r in primes:
        assert is_prime(r)
        # d=2 identity and collision soundness over a deterministic grid.
        for n in range(r):
            for j in range(0, 12):
                left = (n - j) * (n - j) % r
                assert left == (n * n - 2 * j * n + j * j) % r
                identity_cases += 1
            for u in (1, 2, 3, 5):
                for j in range(0, 12):
                    for i in range(0, 12):
                        collision_cases += 1
                        lhs = ((n - j) * (n - j)) % r
                        rhs = (i * u * i * u) % r
                        if lhs == rhs:
                            # Prime r: product (n-j-iu)(n-j+iu) == 0 implies a zero factor.
                            assert ((n - j - i * u) * (n - j + i * u)) % r == 0
                            cand_ok = (n == (j + i * u) % r) or (n == (j - i * u) % r)
                            assert cand_ok
                            collision_sound += 1
        # Relation extraction: for nonzero d1 mod prime r, d1*n+d2=0 has unique n.
        for d1 in range(1, 17):
            inv = pow(d1, -1, r)
            for d2 in range(0, 17):
                recovered = (-d2 * inv) % r
                assert (d1 * recovered + d2) % r == 0
                relation_cases += 1
                relation_sound += 1

    return {
        "primes_checked": primes,
        "identity_cases_checked": identity_cases,
        "collision_cases_checked": collision_cases,
        "collision_sound_cases": collision_sound,
        "relation_cases_checked": relation_cases,
        "relation_sound_cases": relation_sound,
        "algebra_ok": collision_sound > 0 and relation_sound == relation_cases,
    }


def main():
    report_checks, text = check_report()
    algebra = check_algebra()
    out = {
        "ok": all(report_checks.values()) and algebra["algebra_ok"],
        "report_char_count": len(text),
        "report_word_count": len(text.split()),
        "report_section_count": sum(1 for ln in text.splitlines() if ln.startswith("## ")),
        **report_checks,
        **{k: algebra[k] for k in (
            "identity_cases_checked",
            "collision_cases_checked",
            "collision_sound_cases",
            "relation_cases_checked",
            "relation_sound_cases",
            "algebra_ok",
        )},
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
