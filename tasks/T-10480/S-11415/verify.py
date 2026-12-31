#!/usr/bin/env python3
"""Verification script for T-10480: runs ecdlp lean-check on the Lean 4 proof."""

import subprocess
import sys
import json

def main():
    # Run ecdlp lean-check on the proof file
    result = subprocess.run(
        ["ecdlp", "lean-check", "R1009_H1_minimal.lean"],
        capture_output=True,
        text=True,
        cwd="/workspace/T-10480"
    )
    
    # Check if the lean-check passed
    if result.returncode == 0:
        # Verify that the output contains "PASS" and lists the expected theorems
        if "PASS" in result.stdout and "ECDLP.R1009.H1" in result.stdout:
            print(json.dumps({"ok": True}))
            return 0
        else:
            print(json.dumps({"ok": False, "error": "Unexpected output", "stdout": result.stdout}))
            return 1
    else:
        print(json.dumps({"ok": False, "error": "Lean check failed", "stdout": result.stdout, "stderr": result.stderr}))
        return 1

if __name__ == "__main__":
    sys.exit(main())