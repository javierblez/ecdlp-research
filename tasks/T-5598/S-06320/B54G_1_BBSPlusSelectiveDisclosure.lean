import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B54G_1

open Finset

private theorem smul_sum_right {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (r : F) (f : ι → G) :
    r • (∑ i ∈ S, f i) = ∑ i ∈ S, r • f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, smul_add, ih]

/-- `BBS+` Multi-Message Blind Signature & Arbitrary-Subset Selective-Disclosure Zero-Knowledge Presentation
    over ANY `Field F`, `F`-Modules `G1, G2`, Bilinear Pairing `e`, and Disclosed Subset `D ⊆ U`. -/
theorem bbs_plus_selective_disclosure
    {ι F G1 G2 GT : Type*} [DecidableEq ι] [Field F]
    [AddCommGroup G1] [Module F G1] [AddCommGroup G2] [Module F G2]
    (e : G1 → G2 → GT)
    (he_bilin : ∀ (a b : F) (P : G1) (Q : G2), e (a • P) (b • Q) = e ((a * b) • P) Q)
    (U D : Finset ι) (hDU : D ⊆ U)
    (G1_0 H0 : G1) (H : ι → G1) (G2_0 : G2)
    (x eSig s r1 : F) (m : ι → F) (hne : x + eSig ≠ 0) :
    let W := x • G2_0
    let B := G1_0 + s • H0 + ∑ i ∈ U, (m i) • H i
    let A := (x + eSig)⁻¹ • B
    let A' := r1 • A
    let Abar := r1 • B - eSig • A'
    (e A (W + eSig • G2_0) = e B G2_0) ∧
    (e A' W = e Abar G2_0) ∧
    (Abar + eSig • A' - r1 • (G1_0 + ∑ i ∈ D, (m i) • H i) =
      (r1 * s) • H0 + ∑ j ∈ U \ D, (r1 * m j) • H j) := by
  dsimp only
  set B := G1_0 + s • H0 + ∑ i ∈ U, (m i) • H i
  have h1 : e ((x + eSig)⁻¹ • B) (x • G2_0 + eSig • G2_0) = e B G2_0 := by
    rw [← add_smul, he_bilin, inv_mul_cancel₀ hne, one_smul]
  have h2 : e (r1 • (x + eSig)⁻¹ • B) (x • G2_0) = e (r1 • B - eSig • r1 • (x + eSig)⁻¹ • B) G2_0 := by
    rw [smul_smul, he_bilin]
    congr 1
    simp only [smul_smul, ← sub_smul]
    congr 1
    field_simp [hne]; ring
  refine ⟨h1, h2, ?_⟩
  have hbar : (r1 • B - eSig • r1 • (x + eSig)⁻¹ • B) + eSig • r1 • (x + eSig)⁻¹ • B = r1 • B :=
    sub_add_cancel _ _
  rw [hbar]
  dsimp only [B]
  rw [← sum_sdiff hDU, smul_add, smul_add, smul_add, smul_add, smul_smul, smul_sum_right, smul_sum_right]
  have hsub : (r1 • G1_0 + (r1 * s) • H0 + (∑ i ∈ U \ D, r1 • (m i) • H i + ∑ i ∈ D, r1 • (m i) • H i)) -
      (r1 • G1_0 + ∑ i ∈ D, r1 • (m i) • H i) =
      (r1 * s) • H0 + ∑ i ∈ U \ D, r1 • (m i) • H i := by
    abel
  rw [hsub]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul]

end B54G_1
