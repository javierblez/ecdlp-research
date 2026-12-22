import Mathlib.Tactic

/-!
# Rayleigh Quotient, Weyl Inequality, Hadamard, Fischer, and Neumann Series

Five matrix-analysis and spectral-bound theorems:
1. 2x2 diagonal Rayleigh quotient bounds.
2. Weyl perturbation containment.
3. 2x2 Hadamard determinant inequality.
4. 2x2 Fischer determinant inequality.
5. Truncated Neumann series telescoping identity.
-/

namespace RayleighWeylHadamardFischerNeumann

theorem rayleigh_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (l1 l2 x1 x2 : K) (hne : 0 < x1 ^ 2 + x2 ^ 2) :
    let R := (l1 * x1 ^ 2 + l2 * x2 ^ 2) / (x1 ^ 2 + x2 ^ 2)
    min l1 l2 ≤ R ∧ R ≤ max l1 l2 := by
  dsimp only
  exact ⟨(le_div_iff₀ hne).mpr (by nlinarith [min_le_left l1 l2, min_le_right l1 l2, sq_nonneg x1, sq_nonneg x2]),
    (div_le_iff₀ hne).mpr (by nlinarith [le_max_left l1 l2, le_max_right l1 l2, sq_nonneg x1, sq_nonneg x2])⟩

theorem weyl_interval {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam pert eps : K) (h : |pert - lam| ≤ eps) :
    lam - eps ≤ pert ∧ pert ≤ lam + eps := by
  have := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

theorem hadamard_det_two {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c d : K) :
    (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * c + b * d)]

theorem fischer_det_two {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) :
    a * c - b ^ 2 ≤ a * c ∧ (a * c - b ^ 2 = a * c ↔ b = 0) :=
  ⟨by nlinarith [sq_nonneg b], ⟨fun h => sq_eq_zero_iff.mp (by linarith), fun h => by simp [h]⟩⟩

theorem neumann_telescope {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    (1 - a) * (∑ k ∈ Finset.range n, a ^ k) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

end RayleighWeylHadamardFischerNeumann
