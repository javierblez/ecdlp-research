import Mathlib.Tactic

/-!
# Simpson's Rule, Boole's Rule, Romberg Extrapolation, and Aitken Delta-Squared

Formalizes exactness of Simpson's rule for arbitrary cubics, Boole's 5-point
Newton-Cotes rule for arbitrary quintics, Richardson/Romberg error elimination,
the exact 2:1 opposite-sign midpoint-vs-trapezoid error ratio on quadratics,
and exact one-step convergence of Aitken's delta-squared process on geometric sequences.
-/

/-- Simpson's rule is exact for ALL polynomials up to degree 3 over any interval `[a, b]`. -/
theorem simpson_exact_cubic {K : Type} [Field K] [CharZero K]
    (c0 c1 c2 c3 a b : K) :
    let f (x : K) := c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3
    let F (x : K) := c0 * x + c1 * x ^ 2 / 2 + c2 * x ^ 3 / 3 + c3 * x ^ 4 / 4
    ((b - a) / 6) * (f a + 4 * f ((a + b) / 2) + f b) = F b - F a := by
  intro f F
  simp only [f, F]
  ring

/-- Boole's 5-point Newton-Cotes rule is exact for ALL polynomials up to degree 5 on `[a, a + 4h]`. -/
theorem boole_rule_exact_quintic {K : Type} [Field K] [CharZero K]
    (c0 c1 c2 c3 c4 c5 a h : K) :
    let f (x : K) := c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5
    let F (x : K) :=
      c0 * x + c1 * x ^ 2 / 2 + c2 * x ^ 3 / 3 + c3 * x ^ 4 / 4 +
      c4 * x ^ 5 / 5 + c5 * x ^ 6 / 6
    (2 * h / 45) * (7 * f a + 32 * f (a + h) + 12 * f (a + 2 * h) +
      32 * f (a + 3 * h) + 7 * f (a + 4 * h)) = F (a + 4 * h) - F a := by
  intro f F
  simp only [f, F]
  ring

/-- Exact 2:1 opposite-sign leading error ratio between trapezoid and midpoint rules on quadratics. -/
theorem trapezoid_midpoint_error_ratio {K : Type} [Field K] [CharZero K]
    (c0 c1 c2 a b : K) :
    let f (x : K) := c0 + c1 * x + c2 * x ^ 2
    let F (x : K) := c0 * x + c1 * x ^ 2 / 2 + c2 * x ^ 3 / 3
    let T := ((b - a) / 2) * (f a + f b)
    let M := (b - a) * f ((a + b) / 2)
    let I := F b - F a
    (T - I = c2 * (b - a) ^ 3 / 6) ∧
    (M - I = -c2 * (b - a) ^ 3 / 12) ∧
    ((2 * M + T) / 3 = I) := by
  intro f F T M I
  refine ⟨?_, ?_, ?_⟩ <;> simp only [T, M, I, f, F] <;> ring

/-- Richardson / Romberg extrapolation cancels `O(h^2)` and `O(h^4)` error terms identically. -/
theorem richardson_romberg_elimination {K : Type} [Field K] [CharZero K]
    (I e2 e4 h : K) :
    let T (s : K) := I + e2 * s ^ 2 + e4 * s ^ 4
    let R1 (s : K) := (4 * T (s / 2) - T s) / 3
    let R2 (s : K) := (16 * R1 (s / 2) - R1 s) / 15
    (R1 h = I - e4 * h ^ 4 / 4) ∧ (R2 h = I) := by
  intro T R1 R2
  exact ⟨by simp only [R1, T]; ring, by simp only [R2, R1, T]; ring⟩

/-- Aitken's delta-squared acceleration recovers the exact limit `L` of any geometric sequence in 1 step. -/
theorem aitken_delta_squared_exact {K : Type} [Field K]
    (L c r : K) (hc : c ≠ 0) (hr : r ≠ 1) :
    let s0 := L + c
    let s1 := L + c * r
    let s2 := L + c * r ^ 2
    s0 - (s1 - s0) ^ 2 / (s2 - 2 * s1 + s0) = L := by
  intro s0 s1 s2
  have hnum : (s1 - s0) ^ 2 = c ^ 2 * (r - 1) ^ 2 := by simp only [s0, s1]; ring
  have hden : s2 - 2 * s1 + s0 = c * (r - 1) ^ 2 := by simp only [s0, s1, s2]; ring
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  rw [hnum, hden]
  field_simp [hc, hr1]
  simp only [s0]
  ring
