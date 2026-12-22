import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B44G_2

open Finset

/-- Boneh-Boyen (`BB04`, EUROCRYPT 2004) Short Bilinear Pairing Signature Completeness,
    Two-Message Algebraic Relation & Random-Linear-Combination Batch Verification over ANY `Field F`. -/
theorem boneh_boyen_bb04_signature_and_batch_verify
    {ι F GT : Type*} [Field F] [CommGroup GT]
    (epow : GT → F → GT) (gT : GT)
    (hadd : ∀ a b : F, epow gT (a + b) = epow gT a * epow gT b)
    (hzero : epow gT 0 = 1)
    (S : Finset ι) (x : F) (m w : ι → F)
    (hne : ∀ i ∈ S, x + m i ≠ 0) :
    let ePair : F → F → GT := fun u v => epow gT (u * v)
    let sig : ι → F := fun i => (x + m i)⁻¹
    (∀ i ∈ S, ePair (sig i) (x + m i) = epow gT 1) ∧
    (∀ i j, i ∈ S → j ∈ S → sig i - sig j = (m j - m i) / ((x + m i) * (x + m j))) ∧
    (ePair (∑ i ∈ S, w i * sig i) x * ePair (∑ i ∈ S, w i * m i * sig i) 1 =
      epow gT (∑ i ∈ S, w i)) ∧
    (∏ i ∈ S, ePair (w i * sig i) (x + m i) = epow gT (∑ i ∈ S, w i)) := by
  dsimp only
  have hprod : ∏ i ∈ S, epow gT (w i * (x + m i)⁻¹ * (x + m i)) = epow gT (∑ i ∈ S, w i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih =>
      have ha0 : x + m a ≠ 0 := hne a (mem_insert_self a s)
      have hs0 : ∀ i ∈ s, x + m i ≠ 0 := fun i hi => hne i (mem_insert_of_mem hi)
      rw [prod_insert ha, sum_insert ha, hadd, ih hs0]
      congr 1
      field_simp [ha0]
  have h1 : ∀ i ∈ S, epow gT ((x + m i)⁻¹ * (x + m i)) = epow gT 1 := fun i hi => by
    rw [inv_mul_cancel₀ (hne i hi)]
  have h2 : ∀ i j, i ∈ S → j ∈ S →
      (x + m i)⁻¹ - (x + m j)⁻¹ = (m j - m i) / ((x + m i) * (x + m j)) := by
    intro i j hi hj
    have hi0 := hne i hi
    have hj0 := hne j hj
    field_simp [hi0, hj0]; ring
  have hsum : (∑ i ∈ S, w i * (x + m i)⁻¹) * x + (∑ i ∈ S, w i * m i * (x + m i)⁻¹) * 1 =
      ∑ i ∈ S, w i := by
    rw [mul_one, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi0 := hne i hi
    field_simp [hi0]
  refine ⟨h1, h2, ?_, hprod⟩
  rw [← hadd, hsum]

end B44G_2
