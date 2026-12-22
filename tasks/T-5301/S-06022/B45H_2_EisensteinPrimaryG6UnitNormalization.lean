import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace B45H_2

def eMul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)

def eNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

def g6Unit : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)
  | 4 => (-1, -1)
  | 5 => (1, 1)

def isPrimary (z : ℤ × ℤ) : Prop := z.1 % 3 = 1 ∧ z.2 % 3 = 0

/-- Eisenstein `ℤ[ω]` Strongly-Primary `G_6`-Unit Normalization (Existence & Uniqueness for Every
    `3 ∤ N(z)`), Multiplicative Closure & Norm-Mod-3 Congruence Theorem over `ℤ`. -/
theorem eisenstein_primary_g6_unit_normalization :
    (∀ (k : Fin 6) (z : ℤ × ℤ), eNorm (g6Unit k) = 1 ∧ eNorm (eMul (g6Unit k) z) = eNorm z) ∧
    (∀ z : ℤ × ℤ, eNorm z % 3 ≠ 0 → ∃! k : Fin 6, isPrimary (eMul (g6Unit k) z)) ∧
    (∀ z1 z2 : ℤ × ℤ, isPrimary z1 → isPrimary z2 → isPrimary (eMul z1 z2)) ∧
    (∀ z : ℤ × ℤ, isPrimary z → eNorm z % 3 = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k z
    fin_cases k <;> (unfold g6Unit eNorm eMul; constructor <;> ring)
  · intro ⟨a, b⟩ hne
    unfold eNorm at hne; dsimp only at hne
    have hnorm3 : (a ^ 2 - a * b + b ^ 2) % 3 = ((a % 3) ^ 2 - (a % 3) * (b % 3) + (b % 3) ^ 2) % 3 := by
      set qa := a / 3; set ra := a % 3; set qb := b / 3; set rb := b % 3
      have ha : a = 3 * qa + ra := by omega
      have hb : b = 3 * qb + rb := by omega
      have hpoly : a ^ 2 - a * b + b ^ 2 =
          (ra ^ 2 - ra * rb + rb ^ 2) +
          3 * (3 * qa ^ 2 + 2 * qa * ra - 3 * qa * qb - qa * rb - ra * qb + 3 * qb ^ 2 + 2 * qb * rb) := by
        rw [ha, hb]; ring
      rw [hpoly]; omega
    have hra : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hrb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hra with ha0 | ha1 | ha2 <;> rcases hrb with hb0 | hb1 | hb2
    · exfalso; rw [hnorm3, ha0, hb0] at hne; exact hne rfl
    · refine ⟨4, ?_, ?_⟩
      · unfold g6Unit eMul isPrimary; dsimp only; omega
      · intro k hk; fin_cases k <;> unfold g6Unit eMul isPrimary at hk <;> dsimp only at hk <;> first | rfl | omega
    · refine ⟨5, ?_, ?_⟩
      · unfold g6Unit eMul isPrimary; dsimp only; omega
      · intro k hk; fin_cases k <;> unfold g6Unit eMul isPrimary at hk <;> dsimp only at hk <;> first | rfl | omega
    · refine ⟨0, ?_, ?_⟩
      · unfold g6Unit eMul isPrimary; dsimp only; omega
      · intro k hk; fin_cases k <;> unfold g6Unit eMul isPrimary at hk <;> dsimp only at hk <;> first | rfl | omega
    · refine ⟨3, ?_, ?_⟩
      · unfold g6Unit eMul isPrimary; dsimp only; omega
      · intro k hk; fin_cases k <;> unfold g6Unit eMul isPrimary at hk <;> dsimp only at hk <;> first | rfl | omega
    · exfalso; rw [hnorm3, ha1, hb2] at hne; exact hne rfl
    · refine ⟨1, ?_, ?_⟩
      · unfold g6Unit eMul isPrimary; dsimp only; omega
      · intro k hk; fin_cases k <;> unfold g6Unit eMul isPrimary at hk <;> dsimp only at hk <;> first | rfl | omega
    · exfalso; rw [hnorm3, ha2, hb1] at hne; exact hne rfl
    · refine ⟨2, ?_, ?_⟩
      · unfold g6Unit eMul isPrimary; dsimp only; omega
      · intro k hk; fin_cases k <;> unfold g6Unit eMul isPrimary at hk <;> dsimp only at hk <;> first | rfl | omega
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩
    unfold eMul isPrimary; dsimp only
    set qa1 := a1 / 3; set qb1 := b1 / 3; set qa2 := a2 / 3; set qb2 := b2 / 3
    have h1 : a1 = 3 * qa1 + 1 := by omega
    have h2 : b1 = 3 * qb1 := by omega
    have h3 : a2 = 3 * qa2 + 1 := by omega
    have h4 : b2 = 3 * qb2 := by omega
    have hfst : a1 * a2 - b1 * b2 = 1 + 3 * (3 * qa1 * qa2 + qa1 + qa2 - 3 * qb1 * qb2) := by
      rw [h1, h2, h3, h4]; ring
    have hsnd : a1 * b2 + b1 * a2 - b1 * b2 = 3 * ((3 * qa1 + 1) * qb2 + qb1 * (3 * qa2 + 1) - 3 * qb1 * qb2) := by
      rw [h1, h2, h3, h4]; ring
    rw [hfst, hsnd]; omega
  · intro ⟨a, b⟩ ⟨ha, hb⟩
    unfold eNorm; dsimp only
    set qa := a / 3; set qb := b / 3
    have h1 : a = 3 * qa + 1 := by omega
    have h2 : b = 3 * qb := by omega
    have hn : a ^ 2 - a * b + b ^ 2 = 1 + 3 * (3 * qa ^ 2 + 2 * qa - (3 * qa + 1) * qb + 3 * qb ^ 2) := by
      rw [h1, h2]; ring
    rw [hn]; omega

end B45H_2
