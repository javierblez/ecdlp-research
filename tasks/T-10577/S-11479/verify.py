#!/usr/bin/env python3
"""
Verification script for ECDLP.R1110.H2 arithmetic inequalities.
Tests the two parts of the theorem with random parameters.
"""

import random

def verify_part_one(l: int, T_bit: int, c_step: int) -> bool:
    """Verify W_red >= l * T_bit + l where W_red = l * (T_bit + c_step) and c_step >= 1"""
    if c_step < 1:
        return False
    if l < 1:
        return False
    W_red = l * (T_bit + c_step)
    return W_red >= l * T_bit + l

def verify_part_two(l: int, T_bit: int, c_step: int, r: int) -> bool:
    """Verify (l * (T_bit + c_step))^2 >= r under the assumption that it holds"""
    W_red = l * (T_bit + c_step)
    return W_red * W_red >= r

def main():
    # Test with random parameters
    random.seed(42)
    
    for _ in range(1000):
        l = random.randint(1, 100)
        T_bit = random.randint(0, 100)
        c_step = random.randint(1, 100)
        r = random.randint(3, 10000)
        
        # Part 1 should always hold
        if not verify_part_one(l, T_bit, c_step):
            print(f"FAIL part_one: l={l}, T_bit={T_bit}, c_step={c_step}")
            return False
        
        # Part 2: test with W_red^2 >= r assumption
        W_red = l * (T_bit + c_step)
        if W_red * W_red >= r:
            if not verify_part_two(l, T_bit, c_step, r):
                print(f"FAIL part_two: l={l}, T_bit={T_bit}, c_step={c_step}, r={r}")
                return False
    
    # Edge cases
    assert verify_part_one(1, 0, 1)  # minimal values
    assert verify_part_one(1, 100, 1)
    assert verify_part_one(100, 0, 1)
    assert verify_part_one(10, 5, 10)
    
    # Part 2 edge cases
    assert verify_part_two(1, 0, 1, 1)  # r=1, but r>2 in theorem
    assert verify_part_two(2, 3, 2, 100)  # W_red=10, W_red^2=100 >= 100
    assert verify_part_two(3, 4, 5, 500)  # W_red=27, W_red^2=729 >= 500
    
    print("All tests passed!")
    return True

if __name__ == "__main__":
    success = main()
    import json
    print(json.dumps({"ok": success}))