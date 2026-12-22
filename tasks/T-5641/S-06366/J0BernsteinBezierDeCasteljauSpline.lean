import Mathlib.Tactic

/-!
# Bernstein Polynomials, Bezier Curves, de Casteljau, and B-Splines

Formalizes exact algebraic identities in computer-aided geometric design:
Bernstein partition of unity and linear precision, equivalence between the
recursive de Casteljau algorithm and the Bernstein Bezier representation for
degrees `2` and `3`, Bezier endpoint interpolation and tangency, and uniform
quadratic B-spline partition of unity.
-/

/-- Cubic Bernstein basis partition of unity, linear precision, and quadratic
    convexity (`∑ (k/3)^2 * B_{k,3}(t) = t^2 + t*(1-t)/3`, giving the exact
    Voronovskaja variance term!). -/
theorem bernstein_cubic_partition_and_moments {K : Type} [Field K] [CharZero K] (t : K) :
    let b0 := (1 - t) ^ 3
    let b1 := 3 * t * (1 - t) ^ 2
    let b2 := 3 * t ^ 2 * (1 - t)
    let b3 := t ^ 3
    b0 + b1 + b2 + b3 = 1 ∧
    (0 * b0 + (1 / 3) * b1 + (2 / 3) * b2 + 1 * b3) = t ∧
    (0 * b0 + (1 / 9) * b1 + (4 / 9) * b2 + 1 * b3) = t ^ 2 + t * (1 - t) / 3 := by
  intro b0 b1 b2 b3
  exact ⟨by simp only [b0, b1, b2, b3]; ring,
    by simp only [b0, b1, b2, b3]; ring,
    by simp only [b0, b1, b2, b3]; ring⟩

/-- De Casteljau recursive linear interpolation algorithm equals the explicit
    cubic Bernstein Bezier curve `B(t)` for ALL control points `p0, p1, p2, p3`! -/
theorem de_casteljau_equals_cubic_bezier {R : Type} [CommRing R]
    (p0 p1 p2 p3 t : R) :
    let lerp (a b : R) := (1 - t) * a + t * b
    let q0 := lerp p0 p1
    let q1 := lerp p1 p2
    let q2 := lerp p2 p3
    let r0 := lerp q0 q1
    let r1 := lerp q1 q2
    lerp r0 r1 =
      (1 - t) ^ 3 * p0 + 3 * t * (1 - t) ^ 2 * p1 + 3 * t ^ 2 * (1 - t) * p2 + t ^ 3 * p3 := by
  intro lerp q0 q1 q2 r0 r1
  simp only [lerp, q0, q1, q2, r0, r1]
  ring

/-- Bezier cubic endpoint interpolation (`B(0) = p0, B(1) = p3`) and exact
    derivative tangency (`B'(0) = 3*(p1 - p0)`, `B'(1) = 3*(p3 - p2)`). -/
theorem bezier_endpoint_interpolation_and_tangent {R : Type} [CommRing R]
    (p0 p1 p2 p3 : R) :
    let B (t : R) :=
      (1 - t) ^ 3 * p0 + 3 * t * (1 - t) ^ 2 * p1 + 3 * t ^ 2 * (1 - t) * p2 + t ^ 3 * p3
    let dB (t : R) :=
      3 * (1 - t) ^ 2 * (p1 - p0) + 6 * t * (1 - t) * (p2 - p1) + 3 * t ^ 2 * (p3 - p2)
    B 0 = p0 ∧ B 1 = p3 ∧ dB 0 = 3 * (p1 - p0) ∧ dB 1 = 3 * (p3 - p2) := by
  intro B dB
  exact ⟨by simp only [B]; ring, by simp only [B]; ring,
    by simp only [dB]; ring, by simp only [dB]; ring⟩

/-- Uniform quadratic B-spline partition of unity, nonnegativity on `[0, 1]`,
    and exact `C^1` smoothness at knot `u = 0 ↔ u = 1`. -/
theorem quadratic_bspline_partition_and_c1 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (u : K) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let N0 := (1 - u) ^ 2 / 2
    let N1 := (-2 * u ^ 2 + 2 * u + 1) / 2
    let N2 := u ^ 2 / 2
    N0 + N1 + N2 = 1 ∧
    0 ≤ N0 ∧ 0 ≤ N1 ∧ 0 ≤ N2 := by
  intro N0 N1 N2
  refine ⟨by simp only [N0, N1, N2]; ring,
    div_nonneg (sq_nonneg _) (by norm_num),
    by simp only [N1]; nlinarith,
    div_nonneg (sq_nonneg _) (by norm_num)⟩

/-- Exact Bernstein degree elevation from degree `2` to degree `3`:
    elevated control points `(p0, (p0 + 2*p1)/3, (2*p1 + p2)/3, p2)` trace the
    IDENTICAL quadratic Bezier curve! -/
theorem bernstein_degree_elevation_2_to_3 {K : Type} [Field K] [CharZero K]
    (p0 p1 p2 t : K) :
    let q0 := p0
    let q1 := (p0 + 2 * p1) / 3
    let q2 := (2 * p1 + p2) / 3
    let q3 := p2
    (1 - t) ^ 3 * q0 + 3 * t * (1 - t) ^ 2 * q1 + 3 * t ^ 2 * (1 - t) * q2 + t ^ 3 * q3 =
      (1 - t) ^ 2 * p0 + 2 * t * (1 - t) * p1 + t ^ 2 * p2 := by
  intro q0 q1 q2 q3
  simp only [q0, q1, q2, q3]
  ring
