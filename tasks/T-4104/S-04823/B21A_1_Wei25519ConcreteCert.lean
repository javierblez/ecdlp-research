import Mathlib.Tactic.NormNum

namespace B21A_1

def p255 : ℤ := 2 ^ 255 - 19
def A255 : ℤ := 486662
def aW255 : ℤ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa984914a144
def bW255 : ℤ := 0x7b425ed097b425ed097b425ed097b425ed097b425ed097b4260b5e9c7710c864
def xW255 : ℤ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad245a
def v9 : ℤ := 14781619447589544791020593568409986887264606134616475288964881837755586237401

/-- Machine-checked IETF RFC 9380 / LWIG `Wei25519` short-Weierstrass certificate over `p = 2^255 - 19`:
    exact Montgomery-to-Weierstrass parameter shift `x = u + 486662/3`, shifted base point `(xW, v9)`
    on `y^2 = x^3 + aW*x + bW`, and non-singular discriminant. -/
theorem wei25519_concrete_cert :
    (3 * aW255 - (3 - A255 ^ 2)) % p255 = 0 ∧
    (27 * bW255 - A255 * (2 * A255 ^ 2 - 9)) % p255 = 0 ∧
    (3 * xW255 - (3 * 9 + A255)) % p255 = 0 ∧
    (v9 ^ 2 - (xW255 ^ 3 + aW255 * xW255 + bW255)) % p255 = 0 ∧
    (4 * aW255 ^ 3 + 27 * bW255 ^ 2) % p255 ≠ 0 := by
  unfold p255 A255 aW255 bW255 xW255 v9
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B21A_1
