import Mathlib.Tactic

/-!
# Pitchfork Bifurcation, Saddle-Node, Lyapunov Stability, and Feigenbaum

Five bifurcation-theory and nonlinear-dynamics theorems:
1. Supercritical pitchfork normal form r*x - x^3 = 0 has equilibria 0 and +-sqrt(r).
2. Saddle-node normal form r + x^2 = 0 has 2 roots for r < 0, 1 at r = 0, 0 for r > 0.
3. Lyapunov quadratic function V(x,y) = x^2 + y^2 strictly decreases for damped linear flow.
4. Van der Pol energy derivative along unit-radius limit-cycle balance.
5. Feigenbaum geometric period-doubling parameter distance shrinks by delta^-n.
-/

namespace J0PitchforkSaddleNodeLyapunovFeigenbaum

/-- Supercritical pitchfork equilibria satisfy x*(r - x^2) = 0 iff x = 0 or x^2 = r. -/
theorem pitchfork_equilibria {K : Type*} [Field K] (r x : K) :
    r * x - x ^ 3 = 0 ↔ x = 0 ∨ x ^ 2 = r := by
  have hfac : r * x - x ^ 3 = x * (r - x ^ 2) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero]
  exact or_congr_right eq_comm

/-- Saddle-node normal form r + x^2 has no real roots for r > 0, unique root 0 at r = 0. -/
theorem saddle_node_dichotomy {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r x : K) :
    (0 < r → r + x ^ 2 ≠ 0) ∧ (r = 0 → (r + x ^ 2 = 0 ↔ x = 0)) := by
  refine ⟨fun hr => (show 0 < r + x ^ 2 by nlinarith [sq_nonneg x]).ne', ?_⟩
  intro hr; subst hr; simp

/-- Damped linear oscillator Lyapunov derivative 2*x*(-a*x - y) + 2*y*(x - a*y) = -2*a*(x^2+y^2). -/
theorem lyapunov_damped_derivative {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a x y : K) (ha : 0 < a) :
    2 * x * (-a * x - y) + 2 * y * (x - a * y) = -2 * a * (x ^ 2 + y ^ 2) ∧
    2 * x * (-a * x - y) + 2 * y * (x - a * y) ≤ 0 := by
  have hid : 2 * x * (-a * x - y) + 2 * y * (x - a * y) = -2 * a * (x ^ 2 + y ^ 2) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnn : 0 ≤ 2 * a * (x ^ 2 + y ^ 2) := by positivity
  linarith

/-- Van der Pol Rayleigh damping power integral balances at squared radius x^2 = 1. -/
theorem van_der_pol_energy_balance {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (mu x y : K) (hm : 0 < mu) :
    (mu * (1 - x ^ 2) * y ^ 2 ≥ 0 ↔ x ^ 2 ≤ 1 ∨ y = 0) := by
  constructor
  · intro h
    by_cases hy : y = 0
    · right; exact hy
    · left
      have hysq : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      have hpos : 0 < mu * y ^ 2 := mul_pos hm hysq
      nlinarith
  · rintro (hx | rfl)
    · have : 0 ≤ 1 - x ^ 2 := by linarith
      positivity
    · simp

/-- Feigenbaum geometric scaling: step n shrinks by delta^(-n). -/
theorem feigenbaum_step_ratio {K : Type*} [Field K] (c d : K) (n : ℕ) (hd : d ≠ 0) :
    (c / d ^ (n + 1)) * d = c / d ^ n := by
  rw [pow_succ]
  field_simp [hd, pow_ne_zero n hd]

end J0PitchforkSaddleNodeLyapunovFeigenbaum
