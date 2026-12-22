import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

namespace B60G_1

open Finset

/-- `Okamoto` (CRYPTO 1992) Generalized `k`-Base Discrete-Log Representation Identification Protocol over
    ANY `Field F` and `Module F G`: Completeness, HVZK Simulation, 2-Transcript Extraction & Relation Finding. -/
theorem okamoto_kbase_representation_extraction
    {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (I : Finset ι) (B : ι → G) (Y : G) :
    (∀ (x r : ι → F) (c : F),
      ∑ i ∈ I, x i • B i = Y →
      ∑ i ∈ I, (r i + c * x i) • B i = (∑ i ∈ I, r i • B i) + c • Y) ∧
    (∀ (s : ι → F) (c : F),
      let A := (∑ i ∈ I, s i • B i) - c • Y
      ∑ i ∈ I, s i • B i = A + c • Y) ∧
    (∀ (A : G) (c1 c2 : F) (s1 s2 : ι → F), c1 ≠ c2 →
      ∑ i ∈ I, s1 i • B i = A + c1 • Y →
      ∑ i ∈ I, s2 i • B i = A + c2 • Y →
      ∑ i ∈ I, ((s1 i - s2 i) * (c1 - c2)⁻¹) • B i = Y) ∧
    (∀ (x x' : ι → F),
      ∑ i ∈ I, x i • B i = Y → ∑ i ∈ I, x' i • B i = Y →
      (∃ i ∈ I, x i ≠ x' i) →
      ∑ i ∈ I, (x i - x' i) • B i = 0 ∧ ∃ i ∈ I, x i - x' i ≠ 0) := by
  have hsmul : ∀ (s : Finset ι) (c : F) (h : ι → G), c • ∑ i ∈ s, h i = ∑ i ∈ s, c • h i := by
    intro s c h
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, smul_add, ih]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x r c hY
    rw [← hY, hsmul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul]
  · intro s c; dsimp only; abel
  · intro A c1 c2 s1 s2 hne h1 h2
    have hdiff : ∑ i ∈ I, (s1 i - s2 i) • B i = (c1 - c2) • Y := by
      have hl : ∑ i ∈ I, (s1 i - s2 i) • B i = (∑ i ∈ I, s1 i • B i) - (∑ i ∈ I, s2 i • B i) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => sub_smul (s1 i) (s2 i) (B i)
      rw [hl, h1, h2, sub_smul]; abel
    have hinv : (c1 - c2)⁻¹ • ∑ i ∈ I, (s1 i - s2 i) • B i = Y := by
      rw [hdiff, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
    calc ∑ i ∈ I, ((s1 i - s2 i) * (c1 - c2)⁻¹) • B i
        = ∑ i ∈ I, (c1 - c2)⁻¹ • ((s1 i - s2 i) • B i) := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_comm, mul_smul]
      _ = (c1 - c2)⁻¹ • ∑ i ∈ I, (s1 i - s2 i) • B i := (hsmul I _ _).symm
      _ = Y := hinv
  · intro x x' hx hx' ⟨i0, hi0, hne⟩
    refine ⟨?_, i0, hi0, sub_ne_zero.mpr hne⟩
    have hl : ∑ i ∈ I, (x i - x' i) • B i = (∑ i ∈ I, x i • B i) - (∑ i ∈ I, x' i • B i) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sub_smul (x i) (x' i) (B i)
    rw [hl, hx, hx', sub_self]

end B60G_1
