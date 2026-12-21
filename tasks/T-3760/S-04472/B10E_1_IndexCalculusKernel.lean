import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace B10E_1

open Finset

/-- Helper lemma: `(∑ s ∈ S, c s) • X = ∑ s ∈ S, (c s) • X` over any `AddCommGroup G`. -/
theorem sum_zsmul_left {α G : Type*} [AddCommGroup G] (S : Finset α) (c : α → ℤ) (X : G) :
    (∑ s ∈ S, c s) • X = ∑ s ∈ S, c s • X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_zsmul, ih]

/-- Helper lemma: `k • (∑ s ∈ S, f s) = ∑ s ∈ S, k • f s` over any `AddCommGroup G`. -/
theorem zsmul_sum_right {α G : Type*} [AddCommGroup G] (S : Finset α) (k : ℤ) (f : α → G) :
    k • (∑ s ∈ S, f s) = ∑ s ∈ S, k • f s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zsmul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]

/-- Helper lemma: finite double-sum interchange over any `AddCommGroup G`. -/
theorem sum_swap {α β G : Type*} [AddCommGroup G] (S : Finset α) (T : Finset β) (f : α → β → G) :
    ∑ a ∈ S, ∑ b ∈ T, f a b = ∑ b ∈ T, ∑ a ∈ S, f a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => by rw [Finset.sum_insert ha])

/-- Index-calculus linear-algebra kernel extraction over any `AddCommGroup G`:
    given factor-base relations `a j • P + b j • Q = ∑ i ∈ I, M j i • B i` for `j ∈ J`,
    any left-kernel vector `v` with `∀ i ∈ I, ∑ j ∈ J, v j * M j i = 0` eliminates the entire
    factor base `B` and yields the exact ECDLP relation `(∑ v_j a_j) • P + (∑ v_j b_j) • Q = 0`. -/
theorem index_calculus_kernel_elimination {ι κ G : Type*} [AddCommGroup G]
    (J : Finset κ) (I : Finset ι)
    (P Q : G) (B : ι → G) (a b v : κ → ℤ) (M : κ → ι → ℤ)
    (hrel : ∀ j ∈ J, a j • P + b j • Q = ∑ i ∈ I, M j i • B i)
    (hker : ∀ i ∈ I, ∑ j ∈ J, v j * M j i = 0) :
    (∑ j ∈ J, v j * a j) • P + (∑ j ∈ J, v j * b j) • Q = 0 := by
  rw [sum_zsmul_left, sum_zsmul_left, ← Finset.sum_add_distrib]
  have h1 : ∑ j ∈ J, ((v j * a j) • P + (v j * b j) • Q) =
      ∑ j ∈ J, ∑ i ∈ I, (v j * M j i) • B i := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    calc (v j * a j) • P + (v j * b j) • Q
        = v j • (a j • P) + v j • (b j • Q) := by rw [mul_zsmul, mul_zsmul]
      _ = v j • (a j • P + b j • Q) := by rw [zsmul_add]
      _ = v j • (∑ i ∈ I, M j i • B i) := by rw [hrel j hj]
      _ = ∑ i ∈ I, v j • (M j i • B i) := zsmul_sum_right I (v j) (fun i => M j i • B i)
      _ = ∑ i ∈ I, (v j * M j i) • B i := by
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [mul_zsmul]
  rw [h1, sum_swap]
  have hzero : ∀ i ∈ I, ∑ j ∈ J, (v j * M j i) • B i = 0 := by
    intro i hi
    rw [← sum_zsmul_left, hker i hi, zero_zsmul]
  exact Finset.sum_eq_zero hzero

end B10E_1
