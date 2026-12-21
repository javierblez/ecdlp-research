import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace B11E_2

open Finset

private theorem sum_zsmul_left {α G : Type*} [AddCommGroup G] (S : Finset α) (c : α → ℤ) (P : G) :
    (∑ i ∈ S, c i) • P = ∑ i ∈ S, c i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_zsmul, ih]

private theorem zsmul_sum_right {α G : Type*} [AddCommGroup G] (S : Finset α) (k : ℤ) (f : α → G) :
    k • (∑ i ∈ S, f i) = ∑ i ∈ S, k • f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zsmul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]

/-- KZG random linear batch opening aggregation over arbitrary `Finset I` and `AddCommGroup G`:
    collapses `|I|` independent KZG openings at evaluation point `z` into a single pairing check
    `(∑ γ_i • C_i) - (∑ γ_i * y_i) • P = (τ - z) • (∑ γ_i • W_i)`. -/
theorem kzg_batch_opening_same_point {ι G : Type*} [AddCommGroup G]
    (I : Finset ι) (P : G) (C W : ι → G) (y gamma : ι → ℤ) (tau z : ℤ)
    (hopen : ∀ i ∈ I, C i - y i • P = (tau - z) • W i) :
    (∑ i ∈ I, gamma i • C i) - (∑ i ∈ I, gamma i * y i) • P =
      (tau - z) • (∑ i ∈ I, gamma i • W i) := by
  rw [sum_zsmul_left, ← Finset.sum_sub_distrib, zsmul_sum_right]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  calc gamma i • C i - (gamma i * y i) • P
      = gamma i • C i - gamma i • (y i • P) := by rw [mul_zsmul]
    _ = gamma i • (C i - y i • P) := by rw [← zsmul_sub]
    _ = gamma i • ((tau - z) • W i) := by rw [hopen i hi]
    _ = (gamma i * (tau - z)) • W i := by rw [← mul_zsmul]
    _ = ((tau - z) * gamma i) • W i := by rw [Int.mul_comm]
    _ = (tau - z) • (gamma i • W i) := by rw [mul_zsmul]

end B11E_2
