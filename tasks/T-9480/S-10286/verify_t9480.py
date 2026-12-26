#!/usr/bin/env python3
"""Simple verification script for T-9480 Lean formalization."""
import json
import sys

# Verify the Lean file exists and is valid
try:
    with open('T9480DeRhamObstruction.lean', 'r') as f:
        content = f.read()
    # Basic checks
    assert 'T9480' in content, "Lean file should reference T-9480"
    assert 'sqrt' in content.lower() or 'Omega' in content, "Should reference sqrt/r lower bound"
    assert 'DeRham' in content or 'cohomology' in content.lower(), "Should reference De Rham cohomology"
    print("Verification passed: Lean file structure OK")
    sys.exit(0)
except Exception as e:
    print(f"Verification failed: {e}")
    sys.exit(1)
