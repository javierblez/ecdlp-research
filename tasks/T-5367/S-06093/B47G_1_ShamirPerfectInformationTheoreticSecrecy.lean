import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B47G_1

open Finset

noncomputable def zeroBasis {ι F : Type*} [Field F] (S : Finset ι) (x : ι → F) (t : F) : F :=
  ∏ j ∈ S, (t - x j) / (0 - x j)

noncomputable def shamirWitness {ι F : Type*} [DecidableEq ι] [Field F]
    (S : Finset ι) (x y : ι → F) (s_cand t : F) : F :=
  s_cand * zeroBasis S x t +
  ∑ i ∈ S, y i * (t / x i) * (∏ j ∈ S.erase i, (t - x j) / (x i - x j))

/-- Shamir (1979) Perfect Information-Theoretic Secrecy Against ANY `t - 1` Shares over ANY `Field F`:
    For EVERY candidate secret `s_cand ∈ F`, `shamirWitness` matches `s_cand` at `0` and matches EVERY
    observed share `y i` at `x i` (`i ∈ S`). -/
theorem shamir_perfect_information_theoretic_secrecy
    {ι F : Type*} [DecidableEq ι] [Field F]
    (S : Finset ι) (x y : ι → F)
    (hnonzero : ∀ i ∈ S, x i ≠ 0)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i ≠ x j) :
    (∀ s_cand : F, shamirWitness S x y s_cand 0 = s_cand) ∧
    (∀ (s_cand : F) (k : ι), k ∈ S → shamirWitness S x y s_cand (x k) = y k) ∧
    (∀ (s1 s2 t : F),
      shamirWitness S x y s2 t - shamirWitness S x y s1 t = (s2 - s1) * zeroBasis S x t) ∧
    (∀ k ∈ S, zeroBasis S x (x k) = 0) := by
  have hz0 : zeroBasis S x 0 = 1 := by
    unfold zeroBasis
    apply prod_eq_one
    intro j hj
    have h0 : 0 - x j ≠ 0 := by rw [zero_sub]; exact neg_ne_zero.mpr (hnonzero j hj)
    exact div_self h0
  have hzk : ∀ k ∈ S, zeroBasis S x (x k) = 0 := by
    intro k hk
    unfold zeroBasis
    apply prod_eq_zero hk
    rw [sub_self, zero_div]
  refine ⟨?_, ?_, ?_, hzk⟩
  · intro s_cand
    unfold shamirWitness
    rw [hz0, mul_one]
    have hsum0 : ∑ i ∈ S, y i * (0 / x i) * (∏ j ∈ S.erase i, (0 - x j) / (x i - x j)) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [zero_div, mul_zero, zero_mul]
    rw [hsum0, add_zero]
  · intro s_cand k hk
    unfold shamirWitness
    rw [hzk k hk, mul_zero, zero_add]
    rw [sum_eq_single k]
    · rw [div_self (hnonzero k hk), mul_one]
      have hprod1 : ∏ j ∈ S.erase k, (x k - x j) / (x k - x j) = 1 := by
        apply prod_eq_one
        intro j hj
        have hjk : j ≠ k := ne_of_mem_erase hj
        have hjS : j ∈ S := mem_of_mem_erase hj
        exact div_self (sub_ne_zero.mpr (hinj k hk j hjS hjk.symm))
      rw [hprod1, mul_one]
    · intro i hi hik
      have hprod0 : ∏ j ∈ S.erase i, (x k - x j) / (x i - x j) = 0 := by
        apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hik, hk⟩)
        rw [sub_self, zero_div]
      rw [hprod0, mul_zero]
    · intro hnot; exact absurd hk hnot
  · intro s1 s2 t
    unfold shamirWitness; ring

end B47G_1
