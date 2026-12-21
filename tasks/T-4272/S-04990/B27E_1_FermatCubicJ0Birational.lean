import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B27E_1

def f2w {F : Type*} [Field F] (u v : F) : F × F :=
  (12 / (u + v), 36 * (u - v) / (u + v))

def w2f {F : Type*} [Field F] (X Y : F) : F × F :=
  ((36 + Y) / (6 * X), (36 - Y) / (6 * X))

/-- Classical Birational Isomorphism `u^3 + v^3 = 1 ↔ Y^2 = X^3 - 432` (`j = 0` Fermat Cubic)
    over ANY `Field F` (`2 ≠ 0, 3 ≠ 0`), including swap ↔ negation and CM `φ`-intertwining! -/
theorem fermat_cubic_j0_birational {F : Type*} [Field F] (β u v X Y : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hβ : β ^ 3 = 1)
    (hf : u ^ 3 + v ^ 3 = 1) (huv : u + v ≠ 0)
    (hw : Y ^ 2 = X ^ 3 - 432) (hX : X ≠ 0) :
    ((f2w u v).2 ^ 2 = (f2w u v).1 ^ 3 - 432) ∧
    ((w2f X Y).1 ^ 3 + (w2f X Y).2 ^ 3 = 1) ∧
    (w2f (f2w u v).1 (f2w u v).2 = (u, v)) ∧
    (f2w (w2f X Y).1 (w2f X Y).2 = (X, Y)) ∧
    (f2w v u = ((f2w u v).1, -(f2w u v).2)) ∧
    (f2w (β ^ 2 * u) (β ^ 2 * v) = (β * (f2w u v).1, (f2w u v).2)) := by
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by ring
    rw [this]; exact mul_ne_zero h2 h3
  have h12 : (12 : F) ≠ 0 := by
    have : (12 : F) = 2 * 6 := by ring
    rw [this]; exact mul_ne_zero h2 h6
  have hβne : β ≠ 0 := by
    intro h0; rw [h0] at hβ; simp at hβ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold f2w; dsimp only
    have hu3 : u ^ 3 = 1 - v ^ 3 := by
      calc u ^ 3 = (u ^ 3 + v ^ 3) - v ^ 3 := by ring
        _ = 1 - v ^ 3 := by rw [hf]
    field_simp [huv]; ring_nf; rw [hu3]; ring
  · unfold w2f; dsimp only
    field_simp [h2, h3, h6, hX]; ring_nf; rw [hw]; ring
  · unfold w2f f2w; dsimp only
    apply Prod.ext <;> (field_simp [h2, h3, h6, h12, huv]; ring)
  · unfold f2w w2f; dsimp only
    have hsum : (36 + Y) / (6 * X) + (36 - Y) / (6 * X) = 12 / X := by
      field_simp [h2, h3, h6, hX]; ring
    apply Prod.ext
    · rw [hsum]; field_simp [h2, h3, h12, hX]
    · rw [hsum]; field_simp [h2, h3, h6, h12, hX]; ring
  · unfold f2w; dsimp only
    rw [add_comm v u]
    apply Prod.ext
    · rfl
    · field_simp [huv]; ring
  · unfold f2w; dsimp only
    have hden : β ^ 2 * u + β ^ 2 * v = β ^ 2 * (u + v) := by ring
    rw [hden]
    have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβne
    apply Prod.ext
    · field_simp [huv, hβ2]; rw [hβ]
    · field_simp [huv, hβ2]

end B27E_1
