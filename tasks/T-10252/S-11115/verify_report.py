"""Verification script for T-10252 barrier report."""
import sys
import json

with open("REPORT.md", "r") as f:
    content = f.read()

# Check all completion criteria
checks = {
    "census summary": "2644" in content,
    "dichotomy r = #E": "r = #E" in content,
    "dichotomy r <= #E/2": "r <= #E/2" in content,
    "no o(sqrt(r))": "o(sqrt(r))" in content,
    "Theta(sqrt(r))": "Theta(sqrt(r))" in content,
}

all_pass = True
for name, result in checks.items():
    status = "PASS" if result else "FAIL"
    print(f"{name}: {status}")
    if not result:
        all_pass = False

output = {"ok": all_pass}
print(json.dumps(output))
sys.exit(0 if all_pass else 1)