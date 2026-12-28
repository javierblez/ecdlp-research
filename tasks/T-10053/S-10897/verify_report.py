"""Reproduce check: verify the barrier report exists and is non-empty."""
import sys
report_path = "BARRIER_REPORT.md"
try:
    with open(report_path, "r") as f:
        content = f.read()
    if len(content) >= 200:
        print({"ok": True})
    else:
        print({"ok": False, "error": "report too short"})
        sys.exit(1)
except FileNotFoundError:
    print({"ok": False, "error": "report not found"})
    sys.exit(1)