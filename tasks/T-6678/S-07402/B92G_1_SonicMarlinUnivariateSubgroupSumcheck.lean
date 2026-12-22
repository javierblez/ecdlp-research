import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B92G_1

def polyEval {F : Type*} [CommRing F] (n : ℕ) (c : ℕ → F) (x : F) : F :=
  ∑ k ∈ Finset.range n, c k * x ^ k

/-- `Sonic` / `Marlin` Univariate Multiplicative-Subgroup Sumcheck & `AHP` Bilinear Lincheck Theorem
    (Maller et al., CCS 2019 / Chiesa et al., EUROCRYPT 2020). -/
theorem sonic_marlin_univariate_subgroup_sumcheck
    {F : Type*} [CommRing F] :
    (∀ (N : ℕ) (ω : F) (inv_d : ℕ → F) (c : ℕ → F) (h : F → F),
      0 < N → ω ^ N = 1 →
      (∀ k, 1 ≤ k → k < N → (ω ^ k - 1) * inv_d k = 1) →
      (∀ k, 1 ≤ k → k < N → (∑ j ∈ Finset.range N, (ω ^ j) ^ k) = 0) ∧
      (∑ j ∈ Finset.range N, polyEval N c (ω ^ j)) = (N : F) * c 0 ∧
      (∑ j ∈ Finset.range N, (polyEval N c (ω ^ j) + ((ω ^ j) ^ N - 1) * h (ω ^ j))) = (N : F) * c 0) ∧
    (∀ (M : ℕ) (A : ℕ → ℕ → F) (y z : ℕ → F) (α : F),
      (∀ i, i < M → y i = ∑ j ∈ Finset.range M, A i j * z j) →
      (∑ i ∈ Finset.range M, α ^ i * y i) =
      ∑ j ∈ Finset.range M, (∑ i ∈ Finset.range M, α ^ i * A i j) * z j) := by
  have hsum_comm : ∀ (P Q : ℕ) (g : ℕ → ℕ → F),
      (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range Q, g i j) =
      ∑ j ∈ Finset.range Q, ∑ i ∈ Finset.range P, g i j := by
    intro P Q g
    induction P with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hgeom : ∀ (N : ℕ) (r : F), (r - 1) * (∑ j ∈ Finset.range N, r ^ j) = r ^ N - 1 := by
    intro N r
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  constructor
  · intro N ω inv_d c h hN hωN hinv
    have horth : ∀ k, 1 ≤ k → k < N → (∑ j ∈ Finset.range N, (ω ^ j) ^ k) = 0 := by
      intro k hk1 hkN
      have hrew : (∑ j ∈ Finset.range N, (ω ^ j) ^ k) = ∑ j ∈ Finset.range N, (ω ^ k) ^ j := by
        refine Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm, pow_mul]
      rw [hrew]
      have hg : (ω ^ k - 1) * (∑ j ∈ Finset.range N, (ω ^ k) ^ j) = 0 := by
        rw [hgeom N (ω ^ k), ← pow_mul, mul_comm k N, pow_mul, hωN, one_pow, sub_self]
      calc (∑ j ∈ Finset.range N, (ω ^ k) ^ j)
          = ((ω ^ k - 1) * inv_d k) * (∑ j ∈ Finset.range N, (ω ^ k) ^ j) := by rw [hinv k hk1 hkN, one_mul]
        _ = inv_d k * ((ω ^ k - 1) * ∑ j ∈ Finset.range N, (ω ^ k) ^ j) := by ring
        _ = 0 := by rw [hg, mul_zero]
    have hsumf : (∑ j ∈ Finset.range N, polyEval N c (ω ^ j)) = (N : F) * c 0 := by
      unfold polyEval
      rw [hsum_comm]
      have h0 : (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, c k * (ω ^ j) ^ k) =
          ∑ k ∈ Finset.range N, if k = 0 then (N : F) * c 0 else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.mul_sum]
        by_cases hk0 : k = 0
        · subst hk0
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        · have hk1 : 1 ≤ k := by omega
          rw [horth k hk1 (Finset.mem_range.mp hk), mul_zero, if_neg hk0]
      rw [h0]
      simp [Finset.sum_ite_eq', Finset.mem_range.mpr hN]
    refine ⟨horth, hsumf, ?_⟩
    have hvan : (∑ j ∈ Finset.range N, (polyEval N c (ω ^ j) + ((ω ^ j) ^ N - 1) * h (ω ^ j))) =
        ∑ j ∈ Finset.range N, polyEval N c (ω ^ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (ω ^ j) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hωN, one_pow]
      rw [h1, sub_self, zero_mul, add_zero]
    rw [hvan, hsumf]
  · intro M A y z α hy
    have h1 : (∑ i ∈ Finset.range M, α ^ i * y i) =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, α ^ i * A i j * z j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hy i (Finset.mem_range.mp hi), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hsum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]

end B92G_1
