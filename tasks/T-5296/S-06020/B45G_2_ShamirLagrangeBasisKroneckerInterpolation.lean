import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace B45G_2

open Finset

noncomputable def lagBasis {ι F : Type*} [DecidableEq ι] [Field F]
    (S : Finset ι) (x : ι → F) (i : ι) (t : F) : F :=
  ∏ j ∈ S.erase i, (t - x j) / (x i - x j)

noncomputable def lagInterp {ι F : Type*} [DecidableEq ι] [Field F]
    (S : Finset ι) (x y : ι → F) (t : F) : F :=
  ∑ i ∈ S, y i * lagBasis S x i t

/-- Shamir Lagrange Interpolation Basis Kronecker-Delta Law (`L_i(x_j) = δ_{ij}`), Exact Node
    Evaluation & Affine Shift/Scale Invariance over ANY `Field F` and `Finset S`. -/
theorem shamir_lagrange_basis_kronecker_and_eval
    {ι F : Type*} [DecidableEq ι] [Field F]
    (S : Finset ι) (x y : ι → F)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i ≠ x j) :
    (∀ i ∈ S, lagBasis S x i (x i) = 1) ∧
    (∀ i ∈ S, ∀ j ∈ S, j ≠ i → lagBasis S x i (x j) = 0) ∧
    (∀ j ∈ S, lagInterp S x y (x j) = y j) ∧
    (∀ (i : ι) (a b t : F), i ∈ S → a ≠ 0 →
      lagBasis S (fun k => a * x k + b) i (a * t + b) = lagBasis S x i t) := by
  have hdiag : ∀ i ∈ S, lagBasis S x i (x i) = 1 := by
    intro i hi
    unfold lagBasis
    apply prod_eq_one
    intro j hj
    have hji : j ≠ i := ne_of_mem_erase hj
    have hjS : j ∈ S := mem_of_mem_erase hj
    have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (hinj i hi j hjS hji.symm)
    exact div_self hne
  have hoff : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → lagBasis S x i (x j) = 0 := by
    intro i hi j hj hji
    unfold lagBasis
    apply prod_eq_zero (mem_erase.mpr ⟨hji, hj⟩)
    rw [sub_self, zero_div]
  refine ⟨hdiag, hoff, ?_, ?_⟩
  · intro j hj
    unfold lagInterp
    rw [sum_eq_single j]
    · rw [hdiag j hj, mul_one]
    · intro i hi hij
      rw [hoff i hi j hj (Ne.symm hij), mul_zero]
    · intro hnot; exact absurd hj hnot
  · intro i a b t hi ha
    unfold lagBasis
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := ne_of_mem_erase hj
    have hjS : j ∈ S := mem_of_mem_erase hj
    have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (hinj i hi j hjS hji.symm)
    have hne' : (a * x i + b) - (a * x j + b) ≠ 0 := by
      have : (a * x i + b) - (a * x j + b) = a * (x i - x j) := by ring
      rw [this]; exact mul_ne_zero ha hne
    field_simp [hne, hne']; ring

end B45G_2
