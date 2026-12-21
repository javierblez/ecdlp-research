import Mathlib.Tactic.NormNum

namespace B21A_2

def p448 : ℤ := (2 ^ 224) ^ 2 - 2 ^ 224 - 1
def A448 : ℤ := 156326
def aW448 : ℤ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9fffffffffffffffffffffffffffffffffffffffffffffffe1a76d41f
def bW448 : ℤ := 0x5ed097b425ed097b425ed097b425ed097b425ed097b425ed097b425e71c71c71c71c71c71c71c71c71c71c71c71c71c71c72c87b7cc69f70
def xW448 : ℤ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000cb91
def v5 : ℤ := 0x82dca2ed6a0a4e0993675491a7cd90313451a2cb0aaaba2f9f08a23c720c091247fd81dcb9bcf2deeced3b4eaf9885089028ddc2ba84a4e5

/-- Machine-checked IETF RFC 9380 / LWIG `Wei448` short-Weierstrass certificate over `p = 2^448 - 2^224 - 1`:
    exact Montgomery-to-Weierstrass shift `x = u + 156326/3`, shifted base point `(xW, v5)` on `Wei448`,
    and non-singular discriminant. -/
theorem wei448_concrete_cert :
    (3 * aW448 - (3 - A448 ^ 2)) % p448 = 0 ∧
    (27 * bW448 - A448 * (2 * A448 ^ 2 - 9)) % p448 = 0 ∧
    (3 * xW448 - (3 * 5 + A448)) % p448 = 0 ∧
    (v5 ^ 2 - (xW448 ^ 3 + aW448 * xW448 + bW448)) % p448 = 0 ∧
    (4 * aW448 ^ 3 + 27 * bW448 ^ 2) % p448 ≠ 0 := by
  unfold p448 A448 aW448 bW448 xW448 v5
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B21A_2
