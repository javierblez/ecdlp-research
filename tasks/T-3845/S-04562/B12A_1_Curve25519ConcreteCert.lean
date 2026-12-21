import Mathlib.Tactic.NormNum

namespace B12A_1

/-- Exact RFC 7748 `Curve25519` prime `p = 2^255 - 19`, prime subgroup order `l`, and full order `8*l`. -/
def p255 : ℤ := 2 ^ 255 - 19
def l255 : ℤ := 2 ^ 252 + 27742317777372353535851937790883648493
def n255 : ℤ := 8 * l255
def A255 : ℤ := 486662
def v255 : ℤ := 0x20ae19a1b8a086b4e01edd2c7748d14c923d4d7e6d7c61b229e9c5a27eced3d9

/-- Machine-checked `Curve25519` certificate: `p ≡ 5 (mod 8)`, Hasse bound `(p + 1 - 8*l)^2 < 4*p`,
    quadratic-twist cofactor `4 ∣ (2*(p + 1) - 8*l)`, and base point `(9, v255)` on-curve mod `p`. -/
theorem curve25519_concrete_cert :
    p255 % 8 = 5 ∧
    (p255 + 1 - n255) ^ 2 < 4 * p255 ∧
    (2 * (p255 + 1) - n255) % 4 = 0 ∧
    (0 < v255 ∧ v255 < p255) ∧
    (v255 ^ 2 - (9 ^ 3 + A255 * 9 ^ 2 + 9)) % p255 = 0 := by
  unfold p255 n255 l255 A255 v255
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact divisibility form `p255 ∣ (v255^2 - (9^3 + 486662*9^2 + 9))`. -/
theorem curve25519_p_dvd_base_eq : p255 ∣ (v255 ^ 2 - (9 ^ 3 + A255 * 9 ^ 2 + 9)) :=
  Int.dvd_of_emod_eq_zero curve25519_concrete_cert.2.2.2.2

end B12A_1
