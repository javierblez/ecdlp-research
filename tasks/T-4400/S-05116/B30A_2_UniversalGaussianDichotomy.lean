import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B30A_2

def gMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def gNorm {R : Type*} [CommRing R] (x : R × R) : R := x.1 ^ 2 + x.2 ^ 2

def gInv {F : Type*} [Field F] (x : F × F) : F × F :=
  let n := gNorm x
  (x.1 / n, (-x.2) / n)

def gToProd {F : Type*} [Field F] (s : F) (x : F × F) : F × F :=
  (x.1 + s * x.2, x.1 - s * x.2)

def prodToG {F : Type*} [Field F] (s : F) (p : F × F) : F × F :=
  ((p.1 + p.2) / 2, (p.1 - p.2) / (2 * s))

/-- Universal Gaussian Algebra `F[i]/(i^2 + 1)` Inert-Field vs Split-CRT `F × F` Dichotomy Theorem
    over ANY `Field F` (`2 ≠ 0`). -/
theorem universal_gaussian_inert_and_split_crt {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ((∀ s : F, s ^ 2 ≠ -1) →
      (∀ x : F × F, x ≠ (0, 0) → gNorm x ≠ 0 ∧ gMul x (gInv x) = (1, 0) ∧ gMul (gInv x) x = (1, 0)) ∧
      (∀ x y : F × F, gMul x y = (0, 0) → x = (0, 0) ∨ y = (0, 0))) ∧
    (∀ s : F, s ^ 2 = -1 →
      let e1 : F × F := (1 / 2, 1 / (2 * s))
      let e2 : F × F := (1 / 2, (-1) / (2 * s))
      (∀ x y, gToProd s (gMul x y) = ((gToProd s x).1 * (gToProd s y).1, (gToProd s x).2 * (gToProd s y).2)) ∧
      (∀ x, prodToG s (gToProd s x) = x ∧ gToProd s (prodToG s x) = x) ∧
      ((e1.1 + e2.1, e1.2 + e2.2) = (1, 0) ∧ gMul e1 e2 = (0, 0) ∧ gMul e1 e1 = e1 ∧ gMul e2 e2 = e2)) := by
  constructor
  · intro hnsq
    have hnz : ∀ x : F × F, x ≠ (0, 0) → gNorm x ≠ 0 := by
      rintro ⟨a, b⟩ hx h0
      unfold gNorm at h0; dsimp only at h0
      by_cases hb : b = 0
      · rw [hb] at h0
        have ha2 : a * a = 0 := by calc a * a = a ^ 2 + 0 ^ 2 := by ring
          _ = 0 := h0
        have ha : a = 0 := by rcases mul_eq_zero.mp ha2 with h | h <;> exact h
        exact hx (Prod.ext ha hb)
      · apply hnsq (a / b)
        have hsq : a ^ 2 = -b ^ 2 := by
          calc a ^ 2 = (a ^ 2 + b ^ 2) - b ^ 2 := by ring
            _ = 0 - b ^ 2 := by rw [h0]
            _ = -b ^ 2 := by ring
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hb), hsq]; ring
    refine ⟨fun x hx => ?_, ?_⟩
    · have hn := hnz x hx
      rcases x with ⟨a, b⟩
      refine ⟨hn, ?_, ?_⟩
      · unfold gMul gInv; set n := gNorm (a, b)
        apply Prod.ext
        · field_simp [hn]; dsimp only [n, gNorm]; ring
        · field_simp [hn]; ring
      · unfold gMul gInv; set n := gNorm (a, b)
        apply Prod.ext
        · field_simp [hn]; dsimp only [n, gNorm]; ring
        · field_simp [hn]; ring
    · intro x y hxy
      by_cases hx : x = (0, 0)
      · exact Or.inl hx
      · right
        have hnm : gNorm (gMul x y) = gNorm x * gNorm y := by
          rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; unfold gNorm gMul; dsimp only; ring
        rw [hxy] at hnm
        have h0 : gNorm (0, (0 : F)) = 0 := by unfold gNorm; ring
        rw [h0] at hnm
        have hny : gNorm y = 0 := (mul_eq_zero.mp hnm.symm).resolve_left (hnz x hx)
        by_contra hy
        exact hnz y hy hny
  · intro s hs
    have hsne : s ≠ 0 := by
      intro h0; rw [h0] at hs
      exact zero_ne_one (by calc (0 : F) = -(0 ^ 2) := by ring
        _ = -(-1) := by rw [hs]
        _ = 1 := by ring)
    have h2s : 2 * s ≠ 0 := mul_ne_zero h2 hsne
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2
    dsimp only
    refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro ⟨a, b⟩ ⟨c, d⟩; unfold gToProd gMul; dsimp only
      apply Prod.ext <;> (ring_nf; simp only [hs]; ring)
    · rintro ⟨a, b⟩; unfold prodToG gToProd; dsimp only
      constructor
      · apply Prod.ext <;> (field_simp [h2, hsne, h2s]; ring)
      · apply Prod.ext <;> (field_simp [h2, hsne, h2s]; ring)
    · apply Prod.ext <;> (field_simp [h2, hsne, h2s]; ring)
    · unfold gMul; dsimp only
      apply Prod.ext
      · field_simp [h2, h4, hsne, h2s]; rw [hs]; ring
      · field_simp [h2, h4, hsne, h2s]; ring
    · unfold gMul; dsimp only
      apply Prod.ext
      · field_simp [h2, h4, hsne, h2s]; rw [hs]; ring
      · field_simp [h2, h4, hsne, h2s]; ring
    · unfold gMul; dsimp only
      apply Prod.ext
      · field_simp [h2, h4, hsne, h2s]; rw [hs]; ring
      · field_simp [h2, h4, hsne, h2s]; ring

end B30A_2
