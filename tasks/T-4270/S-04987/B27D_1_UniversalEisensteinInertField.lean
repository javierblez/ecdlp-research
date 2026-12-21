import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B27D_1

def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm {R : Type*} [CommRing R] (x : R × R) : R :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def eInv {F : Type*} [Field F] (x : F × F) : F × F :=
  let n := eNorm x
  ((x.1 - x.2) / n, (-x.2) / n)

/-- Universal Eisenstein Inert-Field Theorem over ANY `Field F` (`2 ≠ 0`, `-3` non-square in `F`):
    1. `eNorm (a, b) = a^2 - a*b + b^2 ≠ 0` for every `(a, b) ≠ (0, 0)`.
    2. `eInv` is an exact two-sided field inverse in `F[ω]/(ω^2 + ω + 1)`.
    3. `F[ω]/(ω^2 + ω + 1)` is zero-divisor-free (an integral domain / quadratic extension field)! -/
theorem universal_eisenstein_inert_field {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (hnsq : ∀ s : F, s ^ 2 ≠ -3) :
    (∀ x : F × F, x ≠ (0, 0) → eNorm x ≠ 0) ∧
    (∀ x : F × F, x ≠ (0, 0) → eMul x (eInv x) = (1, 0) ∧ eMul (eInv x) x = (1, 0)) ∧
    (∀ x y : F × F, eMul x y = (0, 0) → x = (0, 0) ∨ y = (0, 0)) := by
  have hnorm_nz : ∀ x : F × F, x ≠ (0, 0) → eNorm x ≠ 0 := by
    rintro ⟨a, b⟩ hx h0
    unfold eNorm at h0; dsimp only at h0
    by_cases hb : b = 0
    · rw [hb] at h0
      have ha2 : a ^ 2 = 0 := by calc a ^ 2 = a ^ 2 - a * 0 + 0 ^ 2 := by ring
        _ = 0 := h0
      have ha : a = 0 := by
        have hmul : a * a = 0 := by calc a * a = a ^ 2 := by ring
          _ = 0 := ha2
        rcases mul_eq_zero.mp hmul with h | h <;> exact h
      exact hx (Prod.ext ha hb)
    · apply hnsq ((2 * a - b) / b)
      have hsq : (2 * a - b) ^ 2 = -3 * b ^ 2 := by
        calc (2 * a - b) ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2) - 3 * b ^ 2 := by ring
          _ = 4 * 0 - 3 * b ^ 2 := by rw [h0]
          _ = -3 * b ^ 2 := by ring
      field_simp [hb]; rw [hsq]; ring
  have hinv_ok : ∀ x : F × F, x ≠ (0, 0) → eMul x (eInv x) = (1, 0) ∧ eMul (eInv x) x = (1, 0) := by
    intro x hx
    have hn : eNorm x ≠ 0 := hnorm_nz x hx
    rcases x with ⟨a, b⟩
    unfold eMul eInv; set n := eNorm (a, b)
    constructor
    · apply Prod.ext
      · field_simp [hn]; dsimp only [n, eNorm]; ring
      · field_simp [hn]; ring
    · apply Prod.ext
      · field_simp [hn]; dsimp only [n, eNorm]; ring
      · field_simp [hn]; ring
  refine ⟨hnorm_nz, hinv_ok, ?_⟩
  intro x y hxy
  by_cases hx : x = (0, 0)
  · exact Or.inl hx
  · right
    have hn : eNorm (eMul x y) = eNorm x * eNorm y := by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; unfold eNorm eMul; dsimp only; ring
    rw [hxy] at hn
    have h0 : eNorm (0, (0 : F)) = 0 := by unfold eNorm; ring
    rw [h0] at hn
    have hnx : eNorm x ≠ 0 := hnorm_nz x hx
    have hny : eNorm y = 0 := (mul_eq_zero.mp hn.symm).resolve_left hnx
    by_contra hy
    exact hnorm_nz y hy hny

end B27D_1
