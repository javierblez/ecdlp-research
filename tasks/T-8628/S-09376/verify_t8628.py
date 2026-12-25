#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8628 (R1034 reproducible artifact).

Runs generate_and_run.py in two fresh temporary directories with p=1009
and seed=1034 (explicit CLI and default invocation), verifies that each run
creates output/results.csv with exactly 50 data rows and columns
r,has_torsion,mean_steps,success_rate, checks every row for valid values,
and confirms byte-identical output for the same seed.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import csv
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

TASK = "T-8628"
P = 1009
SEED = 1034
COLUMNS = ["r", "has_torsion", "mean_steps", "success_rate"]


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def locate_script():
    here = Path(__file__).resolve().parent
    candidates = [here / "generate_and_run.py", Path.cwd() / "generate_and_run.py"]
    for path in candidates:
        if path.exists():
            return path
    return None


def run_once(script_path, args):
    td = tempfile.mkdtemp(prefix="t8628_")
    target = Path(td) / "generate_and_run.py"
    shutil.copyfile(script_path, target)
    try:
        proc = subprocess.run(
            [sys.executable, "generate_and_run.py"] + args,
            cwd=td,
            capture_output=True,
            text=True,
            timeout=120,
        )
        out_file = Path(td) / "output" / "results.csv"
        if proc.returncode != 0 or not out_file.exists():
            return None, False, proc.returncode, proc.stderr[-500:]
        data = out_file.read_bytes()
        return data, True, proc.returncode, ""
    finally:
        shutil.rmtree(td, ignore_errors=True)


def validate_csv(data):
    violations = 0
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return {"header_ok": False, "row_count": 0, "columns_ok": False,
                "values_ok": False, "rows": [], "violations": 1}
    rows = list(csv.reader(text.splitlines()))
    if not rows:
        return {"header_ok": False, "row_count": 0, "columns_ok": False,
                "values_ok": False, "rows": [], "violations": 1}
    header_ok = (rows[0] == COLUMNS)
    if not header_ok:
        violations += 1
    data_rows = rows[1:]
    row_count = len(data_rows)
    columns_ok = all(len(r) == 4 for r in data_rows)
    if not columns_ok:
        violations += 1
    values_ok = True
    r_values = []
    torsion_values = []
    for r in data_rows:
        if len(r) != 4:
            values_ok = False
            violations += 1
            continue
        try:
            rv = int(r[0])
            tv = int(r[1])
            ms = float(r[2])
            sr = float(r[3])
        except ValueError:
            values_ok = False
            violations += 1
            continue
        if not (rv > 1 and is_prime(rv)):
            values_ok = False
            violations += 1
        if tv not in (0, 1):
            values_ok = False
            violations += 1
        if not (ms > 0.0 and 0.0 <= sr <= 1.0):
            values_ok = False
            violations += 1
        r_values.append(rv)
        torsion_values.append(tv)
    return {
        "header_ok": header_ok,
        "row_count": row_count,
        "columns_ok": columns_ok,
        "values_ok": values_ok,
        "distinct_r": len(set(r_values)),
        "has_torsion_true_rows": sum(torsion_values),
        "has_torsion_false_rows": len(torsion_values) - sum(torsion_values),
        "violations": violations,
    }


def main():
    t0 = time.perf_counter()
    out = {"task": TASK, "p": P, "seed": SEED, "no_security_claim": True}
    violations = 0
    script = locate_script()
    out["script_present"] = script is not None
    if script is None:
        violations += 1
        out.update({
            "run1_ok": False, "run2_ok": False, "header_ok": False,
            "row_count": 0, "columns_ok": False, "values_ok": False,
            "deterministic_same_seed": False, "filesize_bytes": 0,
            "violations": 1, "ok": False,
        })
    else:
        data1, ok1, rc1, err1 = run_once(script, ["--p", str(P), "--seed", str(SEED)])
        data2, ok2, rc2, err2 = run_once(script, [])
        out["run1_ok"] = bool(ok1 and data1 is not None)
        out["run2_ok"] = bool(ok2 and data2 is not None)
        if not out["run1_ok"]:
            violations += 1
        if not out["run2_ok"]:
            violations += 1
        out["return_code_run1"] = rc1
        out["return_code_run2"] = rc2
        if data1 is None:
            data1 = b""
        check = validate_csv(data1)
        out.update({
            "header_ok": check["header_ok"],
            "row_count": check["row_count"],
            "columns_ok": check["columns_ok"],
            "values_ok": check["values_ok"],
            "distinct_r_values": check.get("distinct_r", 0),
            "has_torsion_true_rows": check.get("has_torsion_true_rows", 0),
            "has_torsion_false_rows": check.get("has_torsion_false_rows", 0),
            "filesize_bytes": len(data1),
        })
        violations += check["violations"]
        deterministic = (data1 == data2 and len(data1) > 0)
        out["deterministic_same_seed"] = deterministic
        if not deterministic:
            violations += 1
        exactly_50 = (check["row_count"] == 50)
        out["exactly_50_rows"] = exactly_50
        if not exactly_50:
            violations += 1
        out["violations"] = violations
        out["ok"] = (
            violations == 0
            and out["script_present"]
            and out["run1_ok"]
            and out["run2_ok"]
            and out["header_ok"]
            and out["row_count"] == 50
            and out["columns_ok"]
            and out["values_ok"]
            and out["deterministic_same_seed"]
        )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8628 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)
    if not out.get("ok"):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
