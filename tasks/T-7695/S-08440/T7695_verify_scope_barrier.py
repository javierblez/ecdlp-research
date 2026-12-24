#!/usr/bin/env python3
"""Pure-stdlib completeness check for the T-7695 scope-barrier REPORT.md."""


import json
import pathlib


def main():
    text = pathlib.Path("REPORT.md").read_text(encoding="utf-8")
    lower = text.lower()
    has_cheon = "cheon" in lower and "2006" in text
    has_brown_gallant = "brown" in lower and "gallant" in lower and "2004" in text
    has_proved_label = "[proved" in lower or "**proved" in lower
    has_conditional_label = "[conditional" in lower or "**conditional" in lower
    has_aux_input = "[a^2]p" in lower or "a^2" in lower
    has_standard_no_aux = (
        "standard instance" in lower
        and ("not supplied" in lower or "provide no" in lower or "no `[a^2]p`" in lower)
    )
    has_waves = all(s in text for s in ["R970", "R978", "S-02430", "T-0104"])
    has_scope_no_sqrt = (
        "o(sqrt(r))" in lower
        and ("no `o(sqrt(r))`" in lower or "no o(sqrt(r))" in lower)
    )
    sections = sum(1 for line in text.splitlines() if line.startswith("## "))
    ok = all(
        [
            has_cheon,
            has_brown_gallant,
            has_proved_label,
            has_conditional_label,
            has_aux_input,
            has_standard_no_aux,
            has_waves,
            has_scope_no_sqrt,
            sections >= 3,
        ]
    )
    out = {
        "ok": ok,
        "char_count": len(text),
        "word_count": len(text.split()),
        "section_count": sections,
        "has_cheon_2006_citation": has_cheon,
        "has_brown_gallant_2004_citation": has_brown_gallant,
        "has_proved_label": has_proved_label,
        "has_conditional_label": has_conditional_label,
        "has_auxiliary_input_statement": has_aux_input,
        "has_standard_instance_no_aux_statement": has_standard_no_aux,
        "relates_waves_and_T0104": has_waves,
        "states_no_o_sqrt_r_claim": has_scope_no_sqrt,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
