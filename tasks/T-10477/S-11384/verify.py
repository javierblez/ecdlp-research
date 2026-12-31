#!/usr/bin/env python3
"""
Verification script for ECDLP.R1104.H1 Lean 4 proof.
Runs ecdlp lean-check on Main.lean and verifies successful compilation.
"""
import subprocess
import json
import sys

def main():
    # Run lean-check on Main.lean
    result = subprocess.run(
        ["ecdlp", "lean-check", "Main.lean"],
        cwd="/workspace/T-10477",
        capture_output=True,
        text=True,
        timeout=60
    )
    
    # Check if compilation succeeded
    success = result.returncode == 0 and "PASS" in result.stdout
    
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