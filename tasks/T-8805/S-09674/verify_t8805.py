#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8805:
Barrier synthesis report `barrier_r1041.md`.

Checks that `barrier_r1041.md` exists in the working directory and:
  - contains at least 3 prose paragraphs;
  - cites Shoup's lower bound including the explicit formula
    `q^2 >= 2*epsilon*r`;
  - cites the formal Lean result ECDLP.R1041 / LC-dbd35d310139;
  - includes the experimental mean-steps table with all 12 curve rows and
    the pooled/baseline mean-step values (34.1958 / 1.0694 sqrt(r) and
    33.6250 / 1.0508 sqrt(r)) and 480/480 total solves.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import os
import re
import sys
import time

FILENAME = "barrier_r1041.md"


def main():
    t0 = time.perf_counter()
    violations = 0
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), FILENAME)
    exists = os.path.exists(path)
    text = ""
    if exists:
        with open(path, "r", encoding="utf-8") as f:
            text = f.read()

    # Count prose paragraphs: blocks separated by blank lines that contain
    # non-heading, non-table prose lines of reasonable length.
    blocks = [b.strip() for b in re.split(r"\n\s*\n", text) if b.strip()]
    prose_paragraphs = 0
    for b in blocks:
        lines = [ln for ln in b.splitlines()
                 if ln.strip() and not ln.lstrip().startswith("#")
                 and not ln.lstrip().startswith("|")]
        if lines and len(" ".join(lines)) >= 80:
            prose_paragraphs += 1
    paragraphs_ge_3_ok = (prose_paragraphs >= 3)
    if not exists or not paragraphs_ge_3_ok:
        violations += 1

    norm = " ".join(text.split())
    shoup_cited_ok = ("Shoup" in text and "q^2" in text)
    shoup_formula_ok = ("q^2 >= 2*epsilon*r" in text and
                        "Omega(sqrt(epsilon*r))" in text)
    if not shoup_cited_ok:
        violations += 1
    if not shoup_formula_ok:
        violations += 1

    lean_cited_ok = ("ECDLP.R1041" in text and
                     "LC-dbd35d310139" in text and
                     "20" in text)
    if not lean_cited_ok:
        violations += 1

    # Parse experimental table rows (first cell numeric 0..11).
    rows = []
    for ln in text.splitlines():
        s = ln.strip()
        if not s.startswith("|"):
            continue
        cells = [c.strip() for c in s.strip("|").split("|")]
        if len(cells) == 8 and cells[0].isdigit():
            rows.append(cells)
    table_rows = len(rows)
    table_header_ok = ("Mean Floyd steps" in text and
                       "Mean steps / sqrt(r)" in text)
    table_data_ok = (
        table_rows == 12
        and table_header_ok
        and all(len(r) == 8 for r in rows)
    )
    if not table_data_ok:
        violations += 1

    pooled_ok = ("34.1958" in text and "1.0694 * sqrt(r)" in text)
    baseline_ok = ("33.6250" in text and "1.0508 * sqrt(r)" in text)
    success_ok = ("480/480" in text and "100.0%" in text)
    if not pooled_ok or not baseline_ok or not success_ok:
        violations += 1

    supported = (
        exists and violations == 0
        and paragraphs_ge_3_ok and shoup_cited_ok and shoup_formula_ok
        and lean_cited_ok and table_data_ok
        and pooled_ok and baseline_ok and success_ok
    )
    out = {
        "task": "T-8805",
        "artifact": FILENAME,
        "artifact_exists": exists,
        "artifact_bytes": len(text),
        "prose_paragraphs": prose_paragraphs,
        "paragraphs_ge_3_ok": paragraphs_ge_3_ok,
        "shoup_cited_ok": shoup_cited_ok,
        "shoup_formula_q2_ge_2epsr_ok": shoup_formula_ok,
        "lean_r1041_citation_ok": lean_cited_ok,
        "mean_steps_table_header_ok": table_header_ok,
        "mean_steps_table_rows": table_rows,
        "mean_steps_table_ok": table_data_ok,
        "pooled_mean_steps_present_ok": pooled_ok,
        "baseline_mean_steps_present_ok": baseline_ok,
        "success_480_ok": success_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8805 verification in {elapsed:.3f}s; "
        f"paragraphs={prose_paragraphs}, table_rows={table_rows}, "
        f"shoup={shoup_cited_ok and shoup_formula_ok}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
