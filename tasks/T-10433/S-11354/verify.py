#!/usr/bin/env python3
"""Verification script for ECDLP.R1008.H1 Lean 4 proof."""
import subprocess
import sys
import json

def main():
    # Run ecdlp lean-check on Main.lean
    result = subprocess.run(
        ["ecdlp", "lean-check", "Main.lean"],
        cwd="/workspace/T-10433",
        capture_output=True,
        text=True,
        timeout=60
    )
    
    success = result.returncode == 0
    output = {
        "ok": success,
        "returncode": result.returncode,
        "stdout": result.stdout,
        "stderr": result.stderr
    }
    
    print(json.dumps(output))
    return 0 if success else 1

if __name__ == "__main__":
    sys.exit(main())