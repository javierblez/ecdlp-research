#!/usr/bin/env python3
"""Verification script for T-10275: Lean 4 ATG two-error bound and S3 tensor cost model."""
import subprocess
import sys

def main():
    # Run the remote lean-check verification via ecdlp
    result = subprocess.run(
        ["ecdlp", "lean-check", "/workspace/T-10275/Main.lean"],
        capture_output=True,
        text=True
    )
    if result.returncode == 0:
        # Check that output mentions "PASS"
        output = result.stdout + result.stderr
        if "PASS" in output or "accepted" in output.lower():
            print("Verification PASSED: Lean 4 check accepted")
            sys.exit(0)
        else:
            print("Verification: Lean 4 check produced output but status unclear")
            print(output)
            sys.exit(1)
    else:
        print(f"Verification FAILED: Lean 4 check exited with code {result.returncode}")
        print(f"stdout: {result.stdout}")
        print(f"stderr: {result.stderr}")
        sys.exit(1)

if __name__ == "__main__":
    main()