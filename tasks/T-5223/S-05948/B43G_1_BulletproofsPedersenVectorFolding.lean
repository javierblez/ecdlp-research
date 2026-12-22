import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B43G_1

open Finset

private theorem zsmul_sum {ι G : Type*} [AddCommGroup G] (s : Finset ι) (c : ℤ) (f : ι → G) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zsmul_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, zsmul_add, ih]

private theorem sum_zsmul_pt {ι G : Type*} [AddCommGroup G] (s : Finset ι) (f : ι → ℤ) (U : G) :
    (∑ i ∈ s, f i) • U = ∑ i ∈ s, (f i) • U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

/-- Bulletproofs (IEEE S&P 2018) Inner-Product Argument (`IPA`) Single-Round Vector & Generator
    Halving/Folding Theorem over ANY `Finset s` and `AddCommGroup G`. -/
theorem bulletproofs_ipa_single_round_folding
    {ι G : Type*} [AddCommGroup G] (s : Finset ι)
    (GL GR HL HR : ι → G) (U : G)
    (aL aR bL bR : ι → ℤ) (u v : ℤ) (huv : u * v = 1) :
    let P := (∑ i ∈ s, aL i • GL i) + (∑ i ∈ s, aR i • GR i) +
             (∑ i ∈ s, bL i • HL i) + (∑ i ∈ s, bR i • HR i) +
             (∑ i ∈ s, (aL i * bL i + aR i * bR i)) • U
    let L := (∑ i ∈ s, aL i • GR i) + (∑ i ∈ s, bR i • HL i) + (∑ i ∈ s, aL i * bR i) • U
    let R := (∑ i ∈ s, aR i • GL i) + (∑ i ∈ s, bL i • HR i) + (∑ i ∈ s, aR i * bL i) • U
    let a' : ι → ℤ := fun i => u * aL i + v * aR i
    let b' : ι → ℤ := fun i => v * bL i + u * bR i
    let G' : ι → G := fun i => v • GL i + u • GR i
    let H' : ι → G := fun i => u • HL i + v • HR i
    (∑ i ∈ s, a' i * b' i =
      u ^ 2 * (∑ i ∈ s, aL i * bR i) + (∑ i ∈ s, (aL i * bL i + aR i * bR i)) +
      v ^ 2 * (∑ i ∈ s, aR i * bL i)) ∧
    ((u ^ 2) • L + P + (v ^ 2) • R =
      (∑ i ∈ s, a' i • G' i) + (∑ i ∈ s, b' i • H' i) + (∑ i ∈ s, a' i * b' i) • U) := by
  dsimp only
  have hip : ∑ i ∈ s, (u * aL i + v * aR i) * (v * bL i + u * bR i) =
      u ^ 2 * (∑ i ∈ s, aL i * bR i) + (∑ i ∈ s, (aL i * bL i + aR i * bR i)) +
      v ^ 2 * (∑ i ∈ s, aR i * bL i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    calc (u * aL i + v * aR i) * (v * bL i + u * bR i)
        = u ^ 2 * (aL i * bR i) + (u * v) * (aL i * bL i + aR i * bR i) + v ^ 2 * (aR i * bL i) := by ring
      _ = u ^ 2 * (aL i * bR i) + (aL i * bL i + aR i * bR i) + v ^ 2 * (aR i * bL i) := by rw [huv]; ring
  have hGfold : ∑ i ∈ s, (u * aL i + v * aR i) • (v • GL i + u • GR i) =
      (u ^ 2) • (∑ i ∈ s, aL i • GR i) +
      ((∑ i ∈ s, aL i • GL i) + (∑ i ∈ s, aR i • GR i)) +
      (v ^ 2) • (∑ i ∈ s, aR i • GL i) := by
    rw [zsmul_sum, zsmul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [zsmul_add, add_zsmul, add_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
        ← mul_zsmul, ← mul_zsmul]
    have h1 : (u * aL i) * v = aL i := by calc (u * aL i) * v = (u * v) * aL i := by ring
      _ = aL i := by rw [huv, one_mul]
    have h2 : (v * aR i) * u = aR i := by calc (v * aR i) * u = (u * v) * aR i := by ring
      _ = aR i := by rw [huv, one_mul]
    have h3 : (u * aL i) * u = u ^ 2 * aL i := by ring
    have h4 : (v * aR i) * v = v ^ 2 * aR i := by ring
    rw [h1, h2, h3, h4]; abel
  have hHfold : ∑ i ∈ s, (v * bL i + u * bR i) • (u • HL i + v • HR i) =
      (u ^ 2) • (∑ i ∈ s, bR i • HL i) +
      ((∑ i ∈ s, bL i • HL i) + (∑ i ∈ s, bR i • HR i)) +
      (v ^ 2) • (∑ i ∈ s, bL i • HR i) := by
    rw [zsmul_sum, zsmul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [zsmul_add, add_zsmul, add_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
        ← mul_zsmul, ← mul_zsmul]
    have h1 : (v * bL i) * u = bL i := by calc (v * bL i) * u = (u * v) * bL i := by ring
      _ = bL i := by rw [huv, one_mul]
    have h2 : (u * bR i) * v = bR i := by calc (u * bR i) * v = (u * v) * bR i := by ring
      _ = bR i := by rw [huv, one_mul]
    have h3 : (u * bR i) * u = u ^ 2 * bR i := by ring
    have h4 : (v * bL i) * v = v ^ 2 * bL i := by ring
    rw [h1, h2, h3, h4]; abel
  refine ⟨hip, ?_⟩
  rw [hip, hGfold, hHfold]
  simp only [zsmul_add, add_zsmul, ← mul_zsmul]
  abel

end B43G_1
