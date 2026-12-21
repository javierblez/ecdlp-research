import Mathlib.Tactic.NormNum

namespace B14A_1

/-- Goldilocks Solinas prime `p448 = 2^448 - 2^224 - 1 = (2^224)^2 - 2^224 - 1`. -/
def phi448 : ℤ := 2 ^ 224
def p448 : ℤ := phi448 * phi448 - phi448 - 1
def l448 : ℤ := (2 ^ 223) * (2 ^ 223) - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d
def n448 : ℤ := 4 * l448
def v448 : ℤ := 0x82dca2ed6a0a4e0993675491a7cd90313451a2cb0aaaba2f9f08a23c720c091247fd81dcb9bcf2deeced3b4eaf9885089028ddc2ba84a4e5

/-- Machine-checked RFC 7748 `Curve448` certificate: `p448 ≡ 3 (mod 4)`, `p448 ≡ 2 (mod 3)`,
    Hasse bound `(p448 + 1 - 4*l448)^2 < 4*p448`, and base point `(5, v448)` on-curve mod `p448`. -/
theorem curve448_concrete_cert :
    p448 % 4 = 3 ∧
    p448 % 3 = 2 ∧
    (p448 + 1 - n448) ^ 2 < 4 * p448 ∧
    (0 < v448 ∧ v448 < p448) ∧
    (v448 ^ 2 - (5 ^ 3 + 156326 * 5 ^ 2 + 5)) % p448 = 0 := by
  unfold p448 n448 l448 phi448 v448
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact divisibility form `p448 ∣ (v448^2 - (5^3 + 156326*5^2 + 5))`. -/
theorem curve448_p_dvd_base_eq : p448 ∣ (v448 ^ 2 - (5 ^ 3 + 156326 * 5 ^ 2 + 5)) :=
  Int.dvd_of_emod_eq_zero curve448_concrete_cert.2.2.2.2

end B14A_1
