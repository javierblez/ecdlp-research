import Mathlib.Tactic

namespace ECDLP.R1068

/-- Lucas trace sequence t_k = π^k + (t - π)^k governing #E(F_{p^k}) = p^k + 1 - t_k. -/
def frobTrace {R : Type*} [CommRing R] (p t : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | k + 2 => t * frobTrace p t (k + 1) - p * frobTrace p t k

/-- Conjugate Frobenius root π̄ = t - π satisfies the same characteristic polynomial
and Vieta identities π + π̄ = t, π * π̄ = p. -/
theorem frob_conj_properties {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) :
    (t - π) ^ 2 - t * (t - π) + p = 0 ∧ π * (t - π) = p := by
  exact ⟨by linear_combination hπ, by linear_combination -hπ⟩

/-- Frobenius cube recurrence: π^3 = (t^2 - p) * π - t * p. -/
theorem frob_cube {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) :
    π ^ 3 = (t ^ 2 - p) * π - t * p := by
  linear_combination (π + t) * hπ

/-- Frobenius group-order norm identity: (π - 1) * ((t - π) - 1) = p + 1 - t. -/
theorem frob_norm_minus_one {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) :
    (π - 1) * ((t - π) - 1) = p + 1 - t := by
  linear_combination -hπ

/-- Reduction contract ECDLP.R1068.H3: over any commutative ring R with π^2 - t π + p = 0,
1. π^3 = (t^2 - p) π - t p;
2. (π - 1) ((t - π) - 1) = p + 1 - t. -/
theorem H3 {R : Type*} [CommRing R] (p t π : R) (hπ : π ^ 2 - t * π + p = 0) :
    π ^ 3 = (t ^ 2 - p) * π - t * p ∧
    (π - 1) * ((t - π) - 1) = p + 1 - t :=
  ⟨frob_cube hπ, frob_norm_minus_one hπ⟩

/-- Quadratic-twist norm identity: (π + 1) * ((t - π) + 1) = p + 1 + t. -/
theorem frob_norm_plus_one {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) :
    (π + 1) * ((t - π) + 1) = p + 1 + t := by
  linear_combination -hπ

/-- Quadratic extension order factorization:
(π^2 - 1) * ((t - π)^2 - 1) = (p + 1 - t) * (p + 1 + t). -/
theorem frob_ext2_factorization {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) :
    (π ^ 2 - 1) * ((t - π) ^ 2 - 1) = (p + 1 - t) * (p + 1 + t) := by
  have hm := frob_norm_minus_one hπ
  have hp := frob_norm_plus_one hπ
  calc
    (π ^ 2 - 1) * ((t - π) ^ 2 - 1)
      = ((π - 1) * ((t - π) - 1)) * ((π + 1) * ((t - π) + 1)) := by ring
    _ = (p + 1 - t) * (p + 1 + t) := by rw [hm, hp]

/-- General endomorphism norm/degree formula in ℤ[π]:
(a + b π)(a + b(t - π)) = a^2 + a b t + b^2 p. -/
theorem frob_general_norm {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) (a b : R) :
    (a + b * π) * (a + b * (t - π)) = a ^ 2 + a * b * t + b ^ 2 * p := by
  linear_combination -b ^ 2 * hπ

/-- General linear recurrence for powers of Frobenius: π^(k+2) = t * π^(k+1) - p * π^k. -/
theorem frob_power_recurrence {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) (k : ℕ) :
    π ^ (k + 2) = t * π ^ (k + 1) - p * π ^ k := by
  have h2 : π ^ 2 = t * π - p := by linear_combination hπ
  calc
    π ^ (k + 2) = π ^ k * π ^ 2 := by ring
    _ = π ^ k * (t * π - p) := by rw [h2]
    _ = t * π ^ (k + 1) - p * π ^ k := by ring

/-- Exact Lucas power-sum identity for all extension degrees k : ℕ:
π^k + (t - π)^k = frobTrace p t k. -/
theorem frob_power_sum_eq_trace {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) :
    ∀ k : ℕ, π ^ k + (t - π) ^ k = frobTrace p t k
  | 0 => by simp [frobTrace]; ring
  | 1 => by simp [frobTrace]
  | k + 2 => by
    have hconj : (t - π) ^ 2 - t * (t - π) + p = 0 := (frob_conj_properties hπ).1
    have hp1 := frob_power_recurrence hπ k
    have hp2 := frob_power_recurrence hconj k
    have ih1 := frob_power_sum_eq_trace hπ (k + 1)
    have ih0 := frob_power_sum_eq_trace hπ k
    rw [frobTrace, hp1, hp2, ← ih1, ← ih0]
    ring

/-- Frobenius power product identity: π^k * (t - π)^k = p^k for all k : ℕ. -/
theorem frob_power_prod {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) (k : ℕ) :
    π ^ k * (t - π) ^ k = p ^ k := by
  have hprod : π * (t - π) = p := (frob_conj_properties hπ).2
  rw [← mul_pow, hprod]

/-- Universal Weil/Hasse extension-field order identity for all k : ℕ:
(π^k - 1) * ((t - π)^k - 1) = p^k + 1 - frobTrace p t k. -/
theorem frob_ext_order_norm {R : Type*} [CommRing R] {p t π : R}
    (hπ : π ^ 2 - t * π + p = 0) (k : ℕ) :
    (π ^ k - 1) * ((t - π) ^ k - 1) = p ^ k + 1 - frobTrace p t k := by
  have hsum := frob_power_sum_eq_trace hπ k
  have hprod := frob_power_prod hπ k
  calc
    (π ^ k - 1) * ((t - π) ^ k - 1)
      = π ^ k * (t - π) ^ k + 1 - (π ^ k + (t - π) ^ k) := by ring
    _ = p ^ k + 1 - frobTrace p t k := by rw [hprod, hsum]

end ECDLP.R1068
