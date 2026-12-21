import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace B11C_1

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

/-- Bellare-Neven (CCS 2006) / MuSig arbitrary-`n` weighted Schnorr multi-signature completeness
    over any `AddCommGroup G`: summing partial responses `s i = k i + c * (a i * x i)` satisfies
    single-key Schnorr verification against `Xagg = ∑ a i • X i` and `Ragg = ∑ R i`. -/
theorem bellare_neven_multisig_verify {ι G : Type*} [AddCommGroup G]
    (I : Finset ι) (P : G) (X R : ι → G) (x k a : ι → ℤ) (c : ℤ)
    (hX : ∀ i ∈ I, X i = x i • P)
    (hR : ∀ i ∈ I, R i = k i • P) :
    (∑ i ∈ I, (k i + c * (a i * x i))) • P =
      (∑ i ∈ I, R i) + c • (∑ i ∈ I, a i • X i) := by
  rw [sum_zsmul_left, zsmul_sum_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [add_zsmul, hR i hi, hX i hi, mul_zsmul, mul_zsmul]

end B11C_1
