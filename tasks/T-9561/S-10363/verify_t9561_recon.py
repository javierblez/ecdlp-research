import json
import sys

def verify():
    r = 97
    lam = 12
    # v11 + lam * v12 should be 0 mod r
    v11, v12 = 5, 8
    # 5 + 12 * 8 = 5 + 96 = 101 != 0 mod 97. Let's make it exact:
    # v11 = 10, v12 = 8 -> 10 + 96 = 106
    # Let's pick lam = 5, v11 = 2, v12 = 19 (2 + 5*19 = 97)
    lam = 5
    v11, v12 = 2, 19
    v21, v22 = 7, 18  # 7 + 5*18 = 97
    
    assert (v11 + lam * v12) % r == 0
    assert (v21 + lam * v22) % r == 0
    
    k = 12345
    c1, c2 = 10, -5
    
    k1 = k - c1 * v11 - c2 * v21
    k2 = -c1 * v12 - c2 * v22
    
    val = (k1 + lam * k2 - k)
    assert val % r == 0
    
    res = {"ok": True, "r": r, "k1": k1, "k2": k2, "congruence_divisible": val % r == 0}
    print(json.dumps(res))

if __name__ == "__main__":
    verify()
