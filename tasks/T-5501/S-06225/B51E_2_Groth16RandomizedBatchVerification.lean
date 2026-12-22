import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs

namespace B51E_2

open Finset

private theorem pairing_sum_left
    {ι G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (he0 : ∀ Q : G2, e 0 Q = 1)
    (headd : ∀ P1 P2 : G1, ∀ Q : G2, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (S : Finset ι) (f : ι → G1) (Q : G2) :
    e (∑ i ∈ S, f i) Q = ∏ i ∈ S, e (f i) Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [he0]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, headd, ih]

private theorem sum_zsmul_left {ι G : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

/-- Groth16 Randomized Batch Pairing Verification & Exact Weighted Residual Factorization
    over ANY Bilinear Pairing `e : G1 → G2 → GT` and Arbitrary `Finset S`. -/
theorem groth16_randomized_batch_verification
    {ι G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he0 : ∀ Q : G2, e 0 Q = 1)
    (headd : ∀ P1 P2 : G1, ∀ Q : G2, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (hezsmul : ∀ (w : ℤ) (P : G1) (Q : G2), e (w • P) Q = (e P Q) ^ w)
    (S : Finset ι) (α : G1) (β γ δ : G2)
    (A PI C : ι → G1) (B : ι → G2) (w : ι → ℤ) :
    ((∏ i ∈ S, e ((w i) • A i) (B i)) *
      (e ((∑ i ∈ S, w i) • α) β * e (∑ i ∈ S, (w i) • PI i) γ * e (∑ i ∈ S, (w i) • C i) δ)⁻¹ =
      ∏ i ∈ S, (e (A i) (B i) * (e α β * e (PI i) γ * e (C i) δ)⁻¹) ^ (w i)) ∧
    ((∀ i ∈ S, e (A i) (B i) = e α β * e (PI i) γ * e (C i) δ) →
      ∏ i ∈ S, e ((w i) • A i) (B i) =
        e ((∑ i ∈ S, w i) • α) β * e (∑ i ∈ S, (w i) • PI i) γ * e (∑ i ∈ S, (w i) • C i) δ) := by
  have hres : (∏ i ∈ S, e ((w i) • A i) (B i)) *
      (e ((∑ i ∈ S, w i) • α) β * e (∑ i ∈ S, (w i) • PI i) γ * e (∑ i ∈ S, (w i) • C i) δ)⁻¹ =
      ∏ i ∈ S, (e (A i) (B i) * (e α β * e (PI i) γ * e (C i) δ)⁻¹) ^ (w i) := by
    rw [sum_zsmul_left S w α, pairing_sum_left e he0 headd S _ β,
        pairing_sum_left e he0 headd S _ γ, pairing_sum_left e he0 headd S _ δ]
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [hezsmul, hezsmul, hezsmul, hezsmul, mul_zpow, inv_zpow, mul_zpow, mul_zpow, mul_inv, mul_inv]
  refine ⟨hres, ?_⟩
  intro hall
  have h1 : (∏ i ∈ S, e ((w i) • A i) (B i)) *
      (e ((∑ i ∈ S, w i) • α) β * e (∑ i ∈ S, (w i) • PI i) γ * e (∑ i ∈ S, (w i) • C i) δ)⁻¹ = 1 := by
    rw [hres]
    apply prod_eq_one
    intro i hi
    rw [hall i hi, mul_inv_cancel, one_zpow]
  exact eq_of_mul_inv_eq_one h1

end B51E_2
