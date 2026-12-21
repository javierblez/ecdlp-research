import Mathlib.Tactic.NormNum

namespace B16A_2

def p192 : ℤ := 2 ^ 192 - 2 ^ 64 - 1
def b192 : ℤ := 0x64210519E59C80E70FA7E9AB72243049FEB8DEECC146B9B1
def n192 : ℤ := 0xFFFFFFFFFFFFFFFFFFFFFFFF99DEF836146BC9B1B4D22831
def Gx192 : ℤ := 0x188DA80EB03090F67CBF20EB43A18800F4FF0AFD82FF1012
def Gy192 : ℤ := 0x07192B95FFC8DA78631011ED6B24CDD573F977A11E794811

/-- Machine-checked NIST FIPS 186-4 `P-192` (`secp192r1`) Solinas prime, generator `G` on
    `y^2 = x^3 - 3*x + b (mod p)`, non-singular discriminant, and strict Hasse bound. -/
theorem nist_p192_concrete_cert :
    p192 % 12 = 11 ∧
    (Gy192 ^ 2 - (Gx192 ^ 3 - 3 * Gx192 + b192)) % p192 = 0 ∧
    (4 * (-3 : ℤ) ^ 3 + 27 * b192 ^ 2) % p192 ≠ 0 ∧
    (p192 + 1 - n192) ^ 2 < 4 * p192 := by
  unfold p192 b192 n192 Gx192 Gy192
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end B16A_2
