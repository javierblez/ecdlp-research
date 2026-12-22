import Mathlib.Tactic

/-!
# Pitchfork Bifurcation, Saddle-Node, Van der Pol, and Casimir/Hawking Scaling

Five nonlinear-dynamics and quantum-field-theory scaling theorems:
1. Supercritical pitchfork normal-form equilibria x = 0 or x^2 = r.
2. Saddle-node root dichotomy for r > 0 and r = 0.
3. Van der Pol Rayleigh damping sign characterization across |x| = 1.
4. Casimir parallel-plate energy density scaling inverse 4th power of gap d.
5. Hawking black-hole temperature scaling inverse linear in mass M.
-/

namespace PitchforkSaddleNodeVanDerPolCasimir

/-- Pitchfork normal form r*x - x^3 = 0 holds iff x = 0 or x^2 = r. -/
theorem pitchfork_roots {K : Type*} [Field K] (r x : K) :
    r * x - x ^ 3 = 0 ↔ x = 0 ∨ x ^ 2 = r := by
  have hfac : r * x - x ^ 3 = x * (r - x ^ 2) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero]
  exact or_congr_right eq_comm

/-- Saddle-node normal form r + x^2 has no root for r > 0 and unique root 0 at r = 0. -/
theorem saddle_node_roots {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r x : K) :
    (0 < r → r + x ^ 2 ≠ 0) ∧ (r = 0 → (r + x ^ 2 = 0 ↔ x = 0)) := by
  refine ⟨fun hr => (show 0 < r + x ^ 2 by nlinarith [sq_nonneg x]).ne', ?_⟩
  intro hr; subst hr; simp

/-- Van der Pol Rayleigh damping term injects energy iff x^2 <= 1 or y = 0. -/
theorem van_der_pol_damping_sign {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu x y : K) (hm : 0 < mu) :
    0 ≤ mu * (1 - x ^ 2) * y ^ 2 ↔ x ^ 2 ≤ 1 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hy : y = 0
    · right; exact hy
    · left
      have hpos : 0 < mu * y ^ 2 := mul_pos hm (sq_pos_of_ne_zero hy)
      nlinarith
  · rintro (hx | rfl)
    · have : 0 ≤ 1 - x ^ 2 := by linarith
      positivity
    · simp

/-- Casimir force per unit area -c / d^4 increases 16x when plate separation halves. -/
theorem casimir_halving_16x {K : Type*} [Field K] [CharZero K] (c d : K) (hd : d ≠ 0) :
    c / (d / 2) ^ 4 = 16 * (c / d ^ 4) := by
  field_simp [hd]
  ring

/-- Hawking temperature T_H = c / M halves when black-hole mass doubles. -/
theorem hawking_temp_halving {K : Type*} [Field K] [CharZero K] (c M : K) (hM : M ≠ 0) :
    c / (2 * M) = (c / M) / 2 := by
  field_simp [hM]

end PitchforkSaddleNodeVanDerPolCasimir
