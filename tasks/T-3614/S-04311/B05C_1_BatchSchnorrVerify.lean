import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B05C_1

open Finset

/-- Exact residual linear-combination identity for randomized batch Schnorr verification
    over any finite index set `I` and additive commutative group `G`. -/
theorem batch_schnorr_residual_identity {ι G : Type*} [AddCommGroup G]
    (I : Finset ι) (P : G) (Q R : ι → G) (w s e : ι → ℤ) :
    (∑ i ∈ I, w i * s i) • P - (∑ i ∈ I, w i • R i + ∑ i ∈ I, (w i * e i) • Q i) =
      ∑ i ∈ I, w i • (s i • P - R i - e i • Q i) := by
  have hL : (∑ i ∈ I, w i * s i) • P = ∑ i ∈ I, w i • (s i • P) := by
    induction I using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_zsmul, ih, mul_zsmul]
  have hQ : ∑ i ∈ I, (w i * e i) • Q i = ∑ i ∈ I, w i • (e i • Q i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_zsmul]
  rw [hL, hQ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [zsmul_sub, zsmul_sub]
  abel

/-- Randomized batch Schnorr completeness: if every signature `(R i, e i, s i)` is valid for
    public key `Q i`, then the single batched equation passes for every weight vector `w`. -/
theorem batch_schnorr_complete {ι G : Type*} [AddCommGroup G]
    (I : Finset ι) (P : G) (Q R : ι → G) (w s e : ι → ℤ)
    (hvalid : ∀ i ∈ I, s i • P = R i + e i • Q i) :
    (∑ i ∈ I, w i * s i) • P = ∑ i ∈ I, w i • R i + ∑ i ∈ I, (w i * e i) • Q i := by
  have hres := batch_schnorr_residual_identity I P Q R w s e
  have hzero : ∑ i ∈ I, w i • (s i • P - R i - e i • Q i) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [hvalid i hi]
    have : R i + e i • Q i - R i - e i • Q i = 0 := by abel
    rw [this, zsmul_zero]
  rw [hzero] at hres
  exact sub_eq_zero.mp hres

end B05C_1
