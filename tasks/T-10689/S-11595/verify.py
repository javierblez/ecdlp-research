#!/usr/bin/env python3
"""Verification script for T-10689: ECDLP.R1115.H1 Lean 4 proof."""
import subprocess
import json
import sys

def main():
    # Run lean-check on Main.lean
    result = subprocess.run(
        ["ecdlp", "lean-check", "Main.lean"],
        cwd="/workspace/T-10689",
        capture_output=True,
        text=True,
        timeout=60
    )
    
    success = result.returncode == 0 and "PASS" in result.stdout
    print(result.stdout)
    if result.stderr:
        print(result.stderr, file=sys.stderr)
    
    # Output JSON result
    output = {"ok": success}
    print(json.dumps(output))
    return 0 if success else 1

if __name__ == "__main__":
    sys.exit(main())