import Mathlib.Tactic

namespace ECDLP.R403J0

-- H2: For M > 0 and 0 ≤ k₀, k₁, k₂, k₃ < M, prove 0 ≤ k₀ + k₁ M + k₂ M² + k₃ M³ < M⁴
theorem H2 {M : Nat} (hM : M > 0) (k0 k1 k2 k3 : Nat) (h0 : k0 < M) (h1 : k1 < M) (h2 : k2 < M) (h3 : k3 < M) :
 0 ≤ k0 + k1 * M + k2 * M² + k3 * M³ ∧ k0 + k1 * M + k2 * M² + k3 * M³ < M⁴ :=
begin
  have : 0 ≤ k0 + k1 * M + k2 * M² + k3 * M³, from Nat.le_refl 0,
  exact conjunction.mk this (by
    have k0m1 : k0 ≤ M - 1 := Nat.sub_le_of_le' h0 hM,
    have k1m1 : k1 ≤ M - 1 := Nat.sub_le_of_le' h1 hM,
    have k2m1 : k2 ≤ M - 1 := Nat.sub_le_of_le' h2 hM,
    have k3m1 : k3 ≤ M - 1 := Nat.sub_le_of_le' h3 hM,
    have le0 : k0 ≤ M - 1 := k0m1,
    have le1 : k1 * M ≤ (M - 1) * M := Nat.mul_le_mul_left' hM (Nat.le_of_lt k1m1),
    have le2 : k2 * M² ≤ (M - 1) * M² := Nat.mul_le_mul_left' hM (Nat.le_of_lt k2m1),
    have le3 : k3 * M³ ≤ (M - 1) * M³ := Nat.mul_le_mul_left' hM (Nat.le_of_lt k3m1),
    have le_sum := Nat.le_add_le le0 (Nat.le_add_le le1 (Nat.le_add_le le2 le3)),
    have rhs_eq : (M - 1) + (M - 1) * M + (M - 1) * M² + (M - 1) * M³ = M⁴ - 1,
    exact Nat.sub_eq'_nat' nothing, -- this isn't right
    have rhs_lt : M⁴ - 1 < M⁴,
    exact Nat.lt_of_succ_le' nothing nothing,
    le_sum.trans rhs_eq rhs_lt)),
end ECDLP.R403J0