import Mathlib.Tactic

/-!
# Wirtinger, Poincare, Friedrichs, Korn, Log-Sobolev, and Discrete Isoperimetric

Formalizes exact functional-analytic inequalities on finite networks and `2x2`
tensors: the sharp discrete Wirtinger/Poincare inequality on the 4-cycle `C_4`,
Friedrichs Dirichlet coercivity on the 3-node path, the `2D` Korn symmetric/skew
and deviatoric orthogonal decomposition, the 2-point Gross log-Sobolev/Poincare
ratio, and `2D`/`3D` box isoperimetric inequalities.
-/

/-- Discrete Wirtinger / Poincare inequality on the 4-cycle `C_4`:
    for ANY zero-mean vector `x0 + x1 + x2 + x3 = 0`,
    `2 * (x0^2 + x1^2 + x2^2 + x3^2) ≤ (x0-x1)^2 + (x1-x2)^2 + (x2-x3)^2 + (x3-x0)^2`
    (sharp Fiedler spectral gap `λ_2(C_4) = 2`, equality at `(1, 0, -1, 0)`!). -/
theorem wirtinger_poincare_cycle4 {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x0 x1 x2 x3 : K) (hmean : x0 + x1 + x2 + x3 = 0) :
    2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
      (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x0) ^ 2 := by
  have hx13 : x1 + x3 = -(x0 + x2) := by linarith
  have hprod : (x0 + x2) * (x1 + x3) = -(x0 + x2) ^ 2 := by rw [hx13]; ring
  nlinarith [sq_nonneg (x0 + x2)]

/-- Discrete Friedrichs inequality on the 3-node Dirichlet path `(0, x1, x2, x3, 0)`:
    `(1 / 2) * (x1^2 + x2^2 + x3^2) ≤ x1^2 + (x2 - x1)^2 + (x3 - x2)^2 + x3^2`. -/
theorem friedrichs_path3_coercivity {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x1 x2 x3 : K) :
    (1 / 2 : K) * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
      x1 ^ 2 + (x2 - x1) ^ 2 + (x3 - x2) ^ 2 + x3 ^ 2 := by
  nlinarith [sq_nonneg (x1 - x2 / 2), sq_nonneg (x3 - x2 / 2), sq_nonneg x2]

/-- `2D` Korn symmetric/skew and deviatoric Frobenius orthogonal decomposition:
    for ANY `2x2` gradient tensor `M = [[a, b], [c, d]]`,
    `||M||_F^2 = ||S||_F^2 + ||W||_F^2` and `||S||_F^2 = (1/2)*(tr S)^2 + ||S_dev||_F^2`,
    implying `(1/2) * (a + d)^2 ≤ ||S||_F^2 ≤ ||M||_F^2`. -/
theorem korn_2d_tensor_decomposition {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c d : K) :
    let frobM := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
    let frobS := a ^ 2 + d ^ 2 + ((b + c) / 2) ^ 2 + ((b + c) / 2) ^ 2
    let frobW := ((b - c) / 2) ^ 2 + ((c - b) / 2) ^ 2
    let frobDev := ((a - d) / 2) ^ 2 + ((d - a) / 2) ^ 2 + 2 * ((b + c) / 2) ^ 2
    frobM = frobS + frobW ∧
    frobS = (a + d) ^ 2 / 2 + frobDev ∧
    (a + d) ^ 2 / 2 ≤ frobS ∧
    frobS ≤ frobM := by
  intro frobM frobS frobW frobDev
  refine ⟨by simp only [frobM, frobS, frobW]; ring,
    by simp only [frobS, frobDev]; ring,
    by simp only [frobS]; nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)],
    by simp only [frobM, frobS]; nlinarith [sq_nonneg (b - c)]⟩

/-- 2-point Gross log-Sobolev / Poincare exact constant:
    for a uniform Bernoulli variable taking values `a, b`,
    variance `Var = ((a - b) / 2)^2` and Dirichlet form `E = (a - b)^2 / 2`
    satisfy the exact identity `2 * Var = E`. -/
theorem nash_log_sobolev_two_point {K : Type} [Field K] [CharZero K] (a b : K) :
    let μ := (a + b) / 2
    let var := ((a - μ) ^ 2 + (b - μ) ^ 2) / 2
    let dir := (a - b) ^ 2 / 2
    2 * var = dir := by
  intro μ var dir
  simp only [μ, var, dir]
  ring

/-- `2D` and `3D` box isoperimetric inequalities:
    `16 * (a * b) ≤ (2 * (a + b))^2` and `12 * (a*b + b*c + c*a) ≤ (2 * (a + b + c))^2`
    (sharp at squares and cubes!). -/
theorem isoperimetric_box_2d_3d {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K) :
    16 * (a * b) ≤ (2 * (a + b)) ^ 2 ∧
    12 * (a * b + b * c + c * a) ≤ (2 * (a + b + c)) ^ 2 := by
  constructor
  · nlinarith [sq_nonneg (a - b)]
  · nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
