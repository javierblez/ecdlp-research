#!/usr/bin/env python3
"""
Verification script for T-11009 submission.
Runs both the Lean 4 kernel check and the Maurer benchmark verification.
"""
import subprocess
import sys
import json

def run_lean_check():
    """Run Lean 4 kernel check on reductions/R1129.lean"""
    result = subprocess.run(
        ['ecdlp', 'lean-check', 'reductions/R1129.lean'],
        capture_output=True,
        text=True,
        cwd='/workspace/T-11009'
    )
    return result.returncode == 0, result.stdout, result.stderr

def run_benchmark_check():
    """Run benchmark in verification mode"""
    result = subprocess.run(
        ['python3', 'benchmark_maurer.py', '--check'],
        capture_output=True,
        text=True,
        cwd='/workspace/T-11009'
    )
    return result.returncode == 0, result.stdout, result.stderr

def main():
    print("Verifying T-11009 submission...")
    
    # Check Lean 4 proof
    print("\n1. Running Lean 4 kernel check...")
    lean_ok, lean_out, lean_err = run_lean_check()
    if lean_ok:
        print("   ✓ Lean 4 proof verified (zero sorry, standard axioms only)")
    else:
        print("   ✗ Lean 4 proof verification failed")
        print(f"   stdout: {lean_out}")
        print(f"   stderr: {lean_err}")
        return False
    
    # Check benchmark
    print("\n2. Running benchmark verification...")
    bench_ok, bench_out, bench_err = run_benchmark_check()
    if bench_ok and '{"ok":true}' in bench_out:
        print("   ✓ Benchmark verification passed")
    else:
        print("   ✗ Benchmark verification failed")
        print(f"   stdout: {bench_out}")
        print(f"   stderr: {bench_err}")
        return False
    
    print("\n✓ All verifications passed")
    print('{"ok":true}')
    return True

if __name__ == '__main__':
    success = main()
    sys.exit(0 if success else 1)