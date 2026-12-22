import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B35E_1

/-- FRI (Ben-Sasson et al., ICALP 2018) Split-and-Fold Even/Odd Polynomial Recovery, Folding
    Completeness & 2-Challenge Extraction Soundness Theorem over ANY `Field F` (`2 ≠ 0`). -/
theorem fri_split_and_fold_completeness_and_extraction {F : Type*} [Field F]
    (x f_e f_o α α1 α2 : F) (h2 : (2 : F) ≠ 0) (hx : x ≠ 0) :
    let y_pos := f_e + x * f_o
    let y_neg := f_e - x * f_o
    let z1 := f_e + α1 * f_o
    let z2 := f_e + α2 * f_o
    (f_e = (y_pos + y_neg) / 2 ∧ f_o = (y_pos - y_neg) / (2 * x)) ∧
    (f_e + α * f_o = ((x + α) * y_pos + (x - α) * y_neg) / (2 * x)) ∧
    (α1 ≠ α2 →
      f_o = (z1 - z2) / (α1 - α2) ∧
      f_e = (α1 * z2 - α2 * z1) / (α1 - α2) ∧
      y_pos = ((α1 - x) * z2 - (α2 - x) * z1) / (α1 - α2)) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · field_simp [h2]; ring
  · field_simp [h2, hx]; ring
  · field_simp [h2, hx]; ring
  · intro hne
    have hd : α1 - α2 ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hd]; ring
    · field_simp [hd]; ring
    · field_simp [hd]; ring

end B35E_1
