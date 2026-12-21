import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace B25H_1

open Finset

private lemma map_fsum {ι G : Type*} [AddCommGroup G] (φ : G →+ G) (S : Finset ι) (f : ι → G) :
    φ (∑ i ∈ S, f i) = ∑ i ∈ S, φ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, map_add, ih, sum_insert ha]

/-- `j = 0` Arbitrary-`Finset` Deferred-Endomorphism GLV Batch MSM Theorem (used in `arkworks`/`blst`/`gnark`):
    for ANY finite batch `S : Finset ι` of order-`r` points with `φ(P i) = λ • P i` and GLV splits
    `k i = a i + λ * b i + r * q i`,
    `∑ i ∈ S, k i • P i = (∑ i ∈ S, a i • P i) + φ (∑ i ∈ S, b i • P i)`
    (requiring ONLY ONE single call to `φ` at the end of the entire MSM!). -/
theorem j0_glv_deferred_batch_msm {ι G : Type*} [AddCommGroup G]
    (φ : G →+ G) (S : Finset ι) (r lam : ℤ)
    (P : ι → G) (k a b q : ι → ℤ)
    (hr : ∀ i ∈ S, r • P i = 0)
    (hφ : ∀ i ∈ S, φ (P i) = lam • P i)
    (hsplit : ∀ i ∈ S, k i = a i + lam * b i + r * q i) :
    ∑ i ∈ S, k i • P i = (∑ i ∈ S, a i • P i) + φ (∑ i ∈ S, b i • P i) := by
  rw [map_fsum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hqr : (r * q i) • P i = 0 := by rw [mul_comm, mul_zsmul, hr i hi, zsmul_zero]
  rw [hsplit i hi, add_zsmul, add_zsmul, hqr, add_zero, map_zsmul, hφ i hi, ← mul_zsmul, mul_comm (b i) lam]

end B25H_1
