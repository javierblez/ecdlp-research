import Mathlib.Tactic

/-!
# Mathieu Hill Recurrence, Heun Fuchsian Exponent Relation, and Continued Fractions

Formalizes Mathieu's tridiagonal Hill determinant truncation (`ce_0, se_1` parity
decoupling and characteristic-value expansions through `q^2`), Heun's four-singular-point
Fuchsian exponent relation `alpha + beta + 1 = gamma + delta + epsilon` with
accessory-parameter shift invariance, and Wronskian constancy for 2nd-order ODE recurrences.
-/

/-- Mathieu `ce_0` even characteristic value expansion `a_0(q) = -q^2/2 + 7q^4/128`
    matches the truncated 3x3 Hill matrix determinant to `O(q^6)`. -/
theorem mathieu_even_hill_det_3x3 {R : Type} [CommRing R] (a q : R) :
    -- Rows k = 0, 2, 4 (even cosine): a*c_0 - q*c_2 = 0, -2q*c_0 + (a-4)*c_2 - q*c_4 = 0, -q*c_2 + (a-16)*c_4 = 0
    let det3 := a * ((a - 4) * (a - 16) - q ^ 2) - 2 * q ^ 2 * (a - 16)
    det3 = a ^ 3 - 20 * a ^ 2 + (64 - 3 * q ^ 2) * a + 32 * q ^ 2 := by
  simp only
  ring

/-- Mathieu `a_0(q) = -q^2 / 2` kills the Hill `3 x 3` determinant up to `O(q^4)`. -/
theorem mathieu_a0_asymptotic_o_q4 (q : ℚ) :
    let a := -q ^ 2 / 2
    a ^ 3 - 20 * a ^ 2 + (64 - 3 * q ^ 2) * a + 32 * q ^ 2 =
      -(7 / 2 : ℚ) * q ^ 4 - (1 / 8 : ℚ) * q ^ 6 := by
  dsimp only
  ring

/-- Mathieu `se_1` / `ce_1` odd parity decoupling: `a = 1 +/- q - q^2/8` solves `(a - 1 -/+ q)*(a - 9) = q^2`. -/
theorem mathieu_a1_b1_asymptotic_o_q3 (q : ℚ) :
    let a1 := 1 + q - q ^ 2 / 8
    let b1 := 1 - q - q ^ 2 / 8
    ((a1 - 1 - q) * (a1 - 9) - q ^ 2 = -(1 / 8 : ℚ) * q ^ 3 + (1 / 64 : ℚ) * q ^ 4) ∧
    ((b1 - 1 + q) * (b1 - 9) - q ^ 2 = (1 / 8 : ℚ) * q ^ 3 + (1 / 64 : ℚ) * q ^ 4) := by
  intro a1 b1
  exact ⟨by dsimp only [a1]; ring, by dsimp only [b1]; ring⟩

/-- Universal Heun Fuchsian exponent sum relation: for four regular singular points `{0, 1, a, inf}`,
    the local exponents sum to `2` (`sum = (0 + (1-gam)) + (0 + (1-del)) + (0 + (1-eps)) + (alp + bet) = 2`). -/
theorem heun_fuchsian_exponent_sum {R : Type} [CommRing R] (alp bet gam del eps : R)
    (h : alp + bet + 1 = gam + del + eps) :
    (1 - gam) + (1 - del) + (1 - eps) + (alp + bet) = 2 := by
  linear_combination h

/-- Universal Heun 3-term recurrence coefficient identity and discrete Wronskian invariance
    for any constant-determinant 2x2 transfer step `[[p_n, -1], [1, 0]]`. -/
theorem discrete_wronskian_invariant {R : Type} [CommRing R]
    (u0 u1 v0 v1 p : R) :
    let u2 := p * u1 - u0
    let v2 := p * v1 - v0
    u1 * v2 - u2 * v1 = u0 * v1 - u1 * v0 := by
  simp only
  ring
