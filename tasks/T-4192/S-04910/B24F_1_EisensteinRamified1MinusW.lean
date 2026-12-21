import Mathlib.Tactic.Ring

namespace B24F_1

def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2
def eMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Eisenstein Ramified Prime `λ = 1 - ω` (`N(λ) = 3`) Ideal Divisibility Theorem over `ℤ`:
    1. `(1 - ω)^2 = -3*ω` (`eMul (1, -1) (1, -1) = (0, -3)`) and `eNorm 1 (-1) = 3`.
    2. For ALL `a, b : ℤ`, `3 ∣ eNorm a b ↔ 3 ∣ (a + b) ↔ ∃ q1 q2, (a, b) = eMul (1, -1) (q1, q2)`! -/
theorem eisenstein_ramified_1minusw_iff (a b : ℤ) :
    (eMul (1, -1) (1, -1) = (0, -3) ∧ eNorm 1 (-1) = 3) ∧
    (3 ∣ eNorm a b ↔ 3 ∣ (a + b)) ∧
    (3 ∣ (a + b) ↔ ∃ q1 q2 : ℤ, (a, b) = eMul (1, -1) (q1, q2)) := by
  refine ⟨⟨by unfold eMul; decide, by unfold eNorm; decide⟩, ?_, ?_⟩
  · have hid : eNorm a b = (a + b) ^ 2 - 3 * a * b := by unfold eNorm; ring
    constructor
    · intro h3
      have hsq : 3 ∣ (a + b) ^ 2 := by
        rcases h3 with ⟨k, hk⟩
        refine ⟨k + a * b, ?_⟩
        calc (a + b) ^ 2 = eNorm a b + 3 * a * b := by rw [hid]; ring
          _ = 3 * k + 3 * a * b := by rw [hk]
          _ = 3 * (k + a * b) := by ring
      have hmod : (a + b) % 3 = 0 := by
        have hrem : ((a + b) ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd hsq
        set q := (a + b) / 3
        set r := (a + b) % 3
        have hdecomp : a + b = 3 * q + r := (Int.mul_ediv_add_emod (a + b) 3).symm
        have hr0 : 0 ≤ r := Int.emod_nonneg (a + b) (by decide)
        have hr3 : r < 3 := Int.emod_lt_of_pos (a + b) (by decide)
        have hr_sq : (a + b) ^ 2 = 3 * (3 * q ^ 2 + 2 * q * r) + r ^ 2 := by
          rw [hdecomp]; ring
        have hrmod : r ^ 2 % 3 = 0 := by
          rw [hr_sq, Int.mul_add_emod_self_left] at hrem; exact hrem
        have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · exact h0
        · rw [h1] at hrmod; omega
        · rw [h2] at hrmod; omega
      exact Int.dvd_of_emod_eq_zero hmod
    · intro ⟨k, hk⟩
      refine ⟨3 * k ^ 2 - a * b, ?_⟩
      rw [hid, hk]; ring
  · constructor
    · intro ⟨q2, hq2⟩
      refine ⟨a - q2, q2, ?_⟩
      unfold eMul; apply Prod.ext <;> omega
    · rintro ⟨q1, q2, heq⟩
      unfold eMul at heq
      simp only [Prod.mk.injEq] at heq
      exact ⟨q2, by omega⟩

end B24F_1
