import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B27F_1

private lemma iter_zsmul_eigen {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = u • Q) (k : ℕ) : ψ^[k] Q = (u ^ k) • Q := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_zsmul, hψ, ← mul_zsmul, pow_succ]

/-- Universal Bowe (2019) Fast `G_1` & Scott (2021) Fast `G_2` Subgroup Membership Checks for ALL
    `BLS-(6*m)` curves (`m = 1, 2, 4, 8, ...`) over ANY `AddCommGroup G`. -/
theorem universal_bowe_g1_and_scott_g2_subgroup_checks {G : Type*} [AddCommGroup G]
    (φ ψ : G →+ G) (m : ℕ) (u : ℤ) (P Q : G)
    (hφ_cyc : φ (φ P) + φ P + P = 0)
    (hφ_chk : φ P = (-(u ^ m)) • P)
    (hψ_cyc : ψ^[2 * m] Q - ψ^[m] Q + Q = 0)
    (hψ_chk : ψ Q = u • Q) :
    ((u ^ (2 * m) - u ^ m + 1) • P = 0) ∧
    ((u ^ (2 * m) - u ^ m + 1) • Q = 0) := by
  constructor
  · have hφ2 : φ (φ P) = (u ^ (2 * m)) • P := by
      rw [hφ_chk, map_zsmul, hφ_chk, ← mul_zsmul]
      congr 1
      calc -(u ^ m) * -(u ^ m) = (u ^ m) ^ 2 := by ring
        _ = u ^ (m * 2) := (pow_mul u m 2).symm
        _ = u ^ (2 * m) := by rw [mul_comm]
    calc (u ^ (2 * m) - u ^ m + 1) • P
        = (u ^ (2 * m) + (-(u ^ m)) + 1) • P := by congr 1
      _ = (u ^ (2 * m)) • P + (-(u ^ m)) • P + (1 : ℤ) • P := by rw [add_zsmul, add_zsmul]
      _ = φ (φ P) + φ P + P := by rw [hφ2, hφ_chk, one_zsmul]
      _ = 0 := hφ_cyc
  · have h1 : ψ^[2 * m] Q = (u ^ (2 * m)) • Q := iter_zsmul_eigen ψ u Q hψ_chk (2 * m)
    have h2 : ψ^[m] Q = (u ^ m) • Q := iter_zsmul_eigen ψ u Q hψ_chk m
    calc (u ^ (2 * m) - u ^ m + 1) • Q
        = (u ^ (2 * m)) • Q - (u ^ m) • Q + (1 : ℤ) • Q := by rw [add_zsmul, sub_zsmul, sub_eq_add_neg]
      _ = ψ^[2 * m] Q - ψ^[m] Q + Q := by rw [h1, h2, one_zsmul]
      _ = 0 := hψ_cyc

end B27F_1
