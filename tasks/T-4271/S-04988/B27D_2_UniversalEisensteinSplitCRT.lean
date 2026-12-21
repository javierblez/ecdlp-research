import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B27D_2

def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def prodMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1, x.2 * y.2)

def crtToProd {F : Type*} [Field F] (s : F) (x : F × F) : F × F :=
  (x.1 + ((-1 + s) / 2) * x.2, x.1 + ((-1 - s) / 2) * x.2)

def prodToCrt {F : Type*} [Field F] (s : F) (p : F × F) : F × F :=
  ((p.1 * (1 + s) + p.2 * (-1 + s)) / (2 * s), (p.1 - p.2) / s)

/-- Universal Split-Prime CRT Ring Isomorphism `F[ω]/(ω^2 + ω + 1) ≅ F × F` Theorem over ANY
    `Field F` (`2 ≠ 0, 3 ≠ 0`) containing `s` with `s^2 = -3`. -/
theorem universal_eisenstein_split_crt {F : Type*} [Field F] (s : F)
    (hs : s ^ 2 = -3) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    let e1 : F × F := ((1 + s) / (2 * s), 1 / s)
    let e2 : F × F := ((-1 + s) / (2 * s), (-1) / s)
    (∀ x y, crtToProd s (eMul x y) = prodMul (crtToProd s x) (crtToProd s y)) ∧
    (∀ x, prodToCrt s (crtToProd s x) = x ∧ crtToProd s (prodToCrt s x) = x) ∧
    ((e1.1 + e2.1, e1.2 + e2.2) = (1, 0) ∧ eMul e1 e2 = (0, 0) ∧
     eMul e1 e1 = e1 ∧ eMul e2 e2 = e2) ∧
    (∀ x : F × F, (∃ y : F × F, eMul x y = (1, 0)) ↔ ((crtToProd s x).1 ≠ 0 ∧ (crtToProd s x).2 ≠ 0)) := by
  dsimp only
  have hsne : s ≠ 0 := by
    intro h0; rw [h0] at hs
    have h30 : (3 : F) = 0 := by
      calc (3 : F) = -(-3) := by ring
        _ = -(0 ^ 2) := by rw [← hs]
        _ = 0 := by ring
    exact h3 h30
  have h2s : 2 * s ≠ 0 := mul_ne_zero h2 hsne
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hmul : ∀ x y : F × F, crtToProd s (eMul x y) = prodMul (crtToProd s x) (crtToProd s y) := by
    rintro ⟨a, b⟩ ⟨c, d⟩; unfold crtToProd eMul prodMul; dsimp only
    apply Prod.ext
    · field_simp [h2, h4]; ring_nf; simp only [hs]; ring
    · field_simp [h2, h4]; ring_nf; simp only [hs]; ring
  have hinv1 : ∀ x : F × F, prodToCrt s (crtToProd s x) = x := by
    rintro ⟨a, b⟩; unfold prodToCrt crtToProd; dsimp only
    apply Prod.ext <;> (field_simp [h2, hsne, h2s]; ring)
  have hinv2 : ∀ p : F × F, crtToProd s (prodToCrt s p) = p := by
    rintro ⟨u, v⟩; unfold crtToProd prodToCrt; dsimp only
    apply Prod.ext <;> (field_simp [h2, hsne, h2s]; ring)
  refine ⟨hmul, fun x => ⟨hinv1 x, hinv2 x⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply Prod.ext <;> (field_simp [h2, hsne, h2s]; ring)
  · unfold eMul; dsimp only
    apply Prod.ext
    · field_simp [h2, h4, hsne, h2s]; ring_nf; simp only [hs]; ring
    · field_simp [h2, h4, hsne, h2s]; ring
  · unfold eMul; dsimp only
    apply Prod.ext
    · field_simp [h2, h4, hsne, h2s]; ring_nf; simp only [hs]; ring
    · field_simp [h2, h4, hsne, h2s]; ring
  · unfold eMul; dsimp only
    apply Prod.ext
    · field_simp [h2, h4, hsne, h2s]; ring_nf; simp only [hs]; ring
    · field_simp [h2, h4, hsne, h2s]; ring
  · intro x
    constructor
    · rintro ⟨y, hxy⟩
      have hm := congrArg (crtToProd s) hxy
      rw [hmul] at hm
      have h1 : crtToProd s (1, 0) = (1, 1) := by
        unfold crtToProd; dsimp only; apply Prod.ext <;> ring
      rw [h1] at hm
      unfold prodMul at hm
      have hc1 : (crtToProd s x).1 * (crtToProd s y).1 = 1 := congrArg Prod.fst hm
      have hc2 : (crtToProd s x).2 * (crtToProd s y).2 = 1 := congrArg Prod.snd hm
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · rw [h0, zero_mul] at hc1; exact zero_ne_one hc1
      · rw [h0, zero_mul] at hc2; exact zero_ne_one hc2
    · rintro ⟨h1, h2'⟩
      refine ⟨prodToCrt s ((crtToProd s x).1⁻¹, (crtToProd s x).2⁻¹), ?_⟩
      have hres : crtToProd s (eMul x (prodToCrt s ((crtToProd s x).1⁻¹, (crtToProd s x).2⁻¹))) =
          crtToProd s (1, 0) := by
        rw [hmul, hinv2]
        unfold prodMul; dsimp only
        have h10 : crtToProd s (1, 0) = (1, 1) := by
          unfold crtToProd; dsimp only; apply Prod.ext <;> ring
        rw [h10]
        exact Prod.ext (mul_inv_cancel₀ h1) (mul_inv_cancel₀ h2')
      have hfin := congrArg (prodToCrt s) hres
      rwa [hinv1, hinv1] at hfin

end B27D_2
