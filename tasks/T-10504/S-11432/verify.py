#!/usr/bin/env python3
"""Verification script for ECDLP.R1106.H1 Lean 4 proof."""
import subprocess
import sys
import json

def main():
    result = subprocess.run(
        ["ecdlp", "lean-check", "Main.lean"],
        cwd="/workspace/T-10504",
        capture_output=True,
        text=True,
        timeout=60
    )
    
    success = result.returncode == 0 and "PASS" in result.stdout
    print(json.dumps({"ok": success}))
    return 0 if success else 1

if __name__ == "__main__":
    sys.exit(main())