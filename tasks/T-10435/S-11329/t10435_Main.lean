import Mathlib.Tactic

/-!
# `ECDLP.R1008.H3`: mod-6 asymmetry and the guaranteed CM divisor `d = 6`

For a prime-order `j = 0` curve with order `r`, the order-6 CM
automorphism gives `6 ∣ (r - 1)`. This file proves, with no `sorry` and no
custom axioms:

* `mod6_asymmetry`: for `r ≥ 1`, `6 ∣ (r - 1)` implies
  `(r + 1) % 6 = 2` and `3 ∤ (r + 1)`, so the `(r + 1)` variant of
  Cheon's attack has no guaranteed divisor 3 (or divisor 6);
* `r_le_six_A_sq`: the guaranteed divisor `d = 6` in the Cheon bound
  `r ≤ A^2 d` yields the order-6 work floor `r ≤ 6 A^2`;
* `H3`: the combined statement `ECDLP.R1008.H3`.
-/

namespace ECDLP.R1008

/-- If `r ≥ 1` and `6 ∣ (r - 1)`, then `(r + 1) mod 6 = 2`, hence
`3 ∤ (r + 1)`. -/
theorem mod6_asymmetry (r : ℕ) (hr : 1 ≤ r) (h : 6 ∣ r - 1) :
    (r + 1) % 6 = 2 ∧ ¬ 3 ∣ r + 1 := by
  rcases h with ⟨k, hk⟩
  have hrk : r = 6 * k + 1 := by omega
  have hmod6 : (r + 1) % 6 = 2 := by
    rw [hrk]
    omega
  constructor
  · exact hmod6
  · intro h3
    rcases h3 with ⟨m, hm⟩
    have hrk1 : r + 1 = 6 * k + 2 := by omega
    omega

/-- The guaranteed CM divisor `d = 6` in `r ≤ A^2 d` yields
`r ≤ 6 A^2`. -/
theorem r_le_six_A_sq (r A : ℕ) (h : r ≤ A ^ 2 * 6) : r ≤ 6 * A ^ 2 := by
  simpa [Nat.mul_comm] using h

/-- `ECDLP.R1008.H3`: combined mod-6 asymmetry and guaranteed `d = 6`
order-6 floor. -/
theorem H3 :
    (∀ r : ℕ, 1 ≤ r → 6 ∣ r - 1 → (r + 1) % 6 = 2 ∧ ¬ 3 ∣ r + 1) ∧
      (∀ r A : ℕ, r ≤ A ^ 2 * 6 → r ≤ 6 * A ^ 2) :=
  ⟨fun r hr h => mod6_asymmetry r hr h, fun r A h => r_le_six_A_sq r A h⟩

end ECDLP.R1008
