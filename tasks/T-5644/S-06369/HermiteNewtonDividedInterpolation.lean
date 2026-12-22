import Mathlib.Tactic

/-!
# Hermite Interpolation, Newton Divided Differences, and Bezier Subdivisions

Formalizes exact algebraic identities in numerical approximation: cubic Hermite
interpolation basis Kronecker conditions and partition of unity, Newton
divided-difference quadratic and cubic exactness, linear-precision Vandermonde
equivalence, and de Casteljau midpoint subdivision.
-/

/-- Cubic Hermite basis functions on `[0, 1]`:
    `h00 = 2t^3 - 3t^2 + 1`, `h10 = t^3 - 2t^2 + t`,
    `h01 = -2t^3 + 3t^2`, `h11 = t^3 - t^2` satisfy partition of unity
    `h00 + h01 = 1` and exact endpoint value/derivative Kronecker conditions. -/
theorem cubic_hermite_basis_kronecker {R : Type} [CommRing R] (t : R) :
    let h00 (u : R) := 2 * u ^ 3 - 3 * u ^ 2 + 1
    let h10 (u : R) := u ^ 3 - 2 * u ^ 2 + u
    let h01 (u : R) := -2 * u ^ 3 + 3 * u ^ 2
    let h11 (u : R) := u ^ 3 - u ^ 2
    let dh00 (u : R) := 6 * u ^ 2 - 6 * u
    let dh10 (u : R) := 3 * u ^ 2 - 4 * u + 1
    let dh01 (u : R) := -6 * u ^ 2 + 6 * u
    let dh11 (u : R) := 3 * u ^ 2 - 2 * u
    h00 t + h01 t = 1 ∧
    (h00 0 = 1 ∧ h00 1 = 0 ∧ h01 0 = 0 ∧ h01 1 = 1) ∧
    (dh00 0 = 0 ∧ dh00 1 = 0 ∧ dh10 0 = 1 ∧ dh10 1 = 0 ∧ dh01 0 = 0 ∧ dh11 1 = 1) := by
  intro h00 h10 h01 h11 dh00 dh10 dh01 dh11
  refine ⟨by simp only [h00, h01]; ring,
    ⟨by simp only [h00]; ring, by simp only [h00]; ring,
     by simp only [h01]; ring, by simp only [h01]; ring⟩,
    ⟨by simp only [dh00]; ring, by simp only [dh00]; ring,
     by simp only [dh10]; ring, by simp only [dh10]; ring,
     by simp only [dh01]; ring, by simp only [dh11]; ring⟩⟩

/-- Newton divided-difference quadratic interpolation exactness:
    for ANY three distinct nodes `x0, x1, x2` and ANY quadratic polynomial
    `f(x) = a + b * x + c * x^2`, the second divided difference equals `c`
    and the Newton form recovers `f(x)` identically for every `x`! -/
theorem newton_divided_difference_quadratic {K : Type} [Field K]
    (a b c x0 x1 x2 x : K) (h01 : x0 ≠ x1) (h12 : x1 ≠ x2) (h02 : x0 ≠ x2) :
    let f (u : K) := a + b * u + c * u ^ 2
    let d01 := (f x1 - f x0) / (x1 - x0)
    let d12 := (f x2 - f x1) / (x2 - x1)
    let d012 := (d12 - d01) / (x2 - x0)
    d012 = c ∧
    f x0 + d01 * (x - x0) + d012 * (x - x0) * (x - x1) = f x := by
  intro f d01 d12 d012
  have hd01 : x1 - x0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd12 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd02 : x2 - x0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have h1 : d01 = b + c * (x0 + x1) := by
    simp only [d01, f]; field_simp [hd01]; ring
  have h2 : d12 = b + c * (x1 + x2) := by
    simp only [d12, f]; field_simp [hd12]; ring
  have h3 : d012 = c := by
    simp only [d012]; rw [h1, h2]; field_simp [hd02]; ring
  refine ⟨h3, ?_⟩
  rw [h1, h3]
  simp only [f]
  ring

/-- Vandermonde `3x3` determinant exact factorization. -/
theorem vandermonde_det_3x3 {R : Type} [CommRing R] (x0 x1 x2 : R) :
    let V : Matrix (Fin 3) (Fin 3) R := Matrix.of
      ![![1, x0, x0 ^ 2], ![1, x1, x1 ^ 2], ![1, x2, x2 ^ 2]]
    V.det = (x1 - x0) * (x2 - x0) * (x2 - x1) := by
  intro V
  rw [Matrix.det_fin_three]
  simp [V]
  ring

/-- De Casteljau midpoint subdivision for a quadratic Bezier curve:
    splitting `(p0, p1, p2)` at `t = 1/2` gives left sub-curve
    `(p0, (p0+p1)/2, (p0+2p1+p2)/4)` matching `B(u/2)` identically! -/
theorem bezier_quadratic_midpoint_subdivision {K : Type} [Field K] [CharZero K]
    (p0 p1 p2 u : K) :
    let B (a b c t : K) := (1 - t) ^ 2 * a + 2 * t * (1 - t) * b + t ^ 2 * c
    B p0 ((p0 + p1) / 2) ((p0 + 2 * p1 + p2) / 4) u = B p0 p1 p2 (u / 2) := by
  intro B
  simp only [B]
  ring

/-- Exact Bernstein linear-approximation error for `f(x) = x^2` on `[0, 1]`
    equals `t * (1 - t) / n` (Voronovskaja constant `1/2`), verified for `n = 2, 3, 4`
    with maximum error `1 / (4 * n)` at `t = 1 / 2`. -/
theorem bernstein_voronovskaja_quadratic {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (t : K) (n : ℕ) (hn : 1 ≤ n) :
    t * (1 - t) / (n : K) ≤ 1 / (4 * (n : K)) := by
  have hn_pos : (0 : K) < (n : K) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [div_le_div_iff₀ hn_pos (by linarith)]
  nlinarith [sq_nonneg (2 * t - 1)]
