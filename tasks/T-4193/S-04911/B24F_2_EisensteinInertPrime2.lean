import Mathlib.Tactic.Ring

namespace B24F_2

def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Eisenstein Inert Prime `2` Complete Divisibility & Odd-Norm Theorem over `ℤ`:
    1. `2 ∣ eNorm a b ↔ (2 ∣ a ∧ 2 ∣ b)` (inertness of `2` in `ℤ[ω]`).
    2. `2 ∣ eNorm a b ↔ 4 ∣ eNorm a b` (no Eisenstein norm is singly even!).
    3. Whenever `¬(2 ∣ a ∧ 2 ∣ b)`, `eNorm a b % 4 = 1 ∨ eNorm a b % 4 = 3`. -/
theorem eisenstein_inert_prime2_iff (a b : ℤ) :
    (2 ∣ eNorm a b ↔ (2 ∣ a ∧ 2 ∣ b)) ∧
    (2 ∣ eNorm a b ↔ 4 ∣ eNorm a b) ∧
    (¬(2 ∣ a ∧ 2 ∣ b) → (eNorm a b % 4 = 1 ∨ eNorm a b % 4 = 3)) := by
  set qa := a / 2; set ra := a % 2
  set qb := b / 2; set rb := b % 2
  have hdeca : a = 2 * qa + ra := (Int.mul_ediv_add_emod a 2).symm
  have hdecb : b = 2 * qb + rb := (Int.mul_ediv_add_emod b 2).symm
  have hra : ra = 0 ∨ ra = 1 := by
    have h0 : 0 ≤ ra := Int.emod_nonneg a (by decide)
    have h2 : ra < 2 := Int.emod_lt_of_pos a (by decide)
    omega
  have hrb : rb = 0 ∨ rb = 1 := by
    have h0 : 0 ≤ rb := Int.emod_nonneg b (by decide)
    have h2 : rb < 2 := Int.emod_lt_of_pos b (by decide)
    omega
  have hexp : eNorm a b = 4 * (qa ^ 2 - qa * qb + qb ^ 2) +
      2 * (qa * (2 * ra - rb) + qb * (2 * rb - ra)) + (ra ^ 2 - ra * rb + rb ^ 2) := by
    unfold eNorm; rw [hdeca, hdecb]; ring
  have hiff1 : 2 ∣ eNorm a b ↔ (2 ∣ a ∧ 2 ∣ b) := by
    constructor
    · intro ⟨k, hk⟩
      rcases hra with ha0 | ha1 <;> rcases hrb with hb0 | hb1
      · exact ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0⟩
      · rw [ha0, hb1] at hexp; omega
      · rw [ha1, hb0] at hexp; omega
      · rw [ha1, hb1] at hexp; omega
    · rintro ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩
      exact ⟨2 * (ka ^ 2 - ka * kb + kb ^ 2), by unfold eNorm; rw [hka, hkb]; ring⟩
  have hiff2 : 2 ∣ eNorm a b ↔ 4 ∣ eNorm a b := by
    constructor
    · intro h2
      rcases hiff1.mp h2 with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩
      exact ⟨ka ^ 2 - ka * kb + kb ^ 2, by unfold eNorm; rw [hka, hkb]; ring⟩
    · intro ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
  refine ⟨hiff1, hiff2, ?_⟩
  intro hnot
  have hne : ¬(2 ∣ eNorm a b) := fun h => hnot (hiff1.mp h)
  have hmod2 : eNorm a b % 2 = 1 := by
    have h0 : 0 ≤ eNorm a b % 2 := Int.emod_nonneg _ (by decide)
    have h2 : eNorm a b % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    have hnz : eNorm a b % 2 ≠ 0 := fun h => hne (Int.dvd_of_emod_eq_zero h)
    omega
  omega

end B24F_2
