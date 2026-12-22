import Mathlib.Tactic

/-!
# Lagrange Interpolation, Neville's Recursion, Barycentric Form, and Clenshaw Evaluation

Formalizes the 3-node Lagrange basis partition of unity and exact quadratic
reproduction, Neville's triangular recursion agreeing identically with Lagrange,
the second barycentric interpolation form, and Clenshaw's backward recurrence
for Chebyshev `T_n` evaluation at degrees 3 and 4 over any commutative ring.
-/

/-- 3-node Lagrange basis forms a partition of unity and reproduces any quadratic identically. -/
theorem lagrange_3pt_reproduction {K : Type} [Field K]
    (x0 x1 x2 a b c x : K)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    let L0 := (x - x1) * (x - x2) / ((x0 - x1) * (x0 - x2))
    let L1 := (x - x0) * (x - x2) / ((x1 - x0) * (x1 - x2))
    let L2 := (x - x0) * (x - x1) / ((x2 - x0) * (x2 - x1))
    let p (t : K) := a + b * t + c * t ^ 2
    (L0 + L1 + L2 = 1) ∧ (p x0 * L0 + p x1 * L1 + p x2 * L2 = p x) := by
  intro L0 L1 L2 p
  have d01 : x0 - x1 ≠ 0 := sub_ne_zero.mpr h01
  have d02 : x0 - x2 ≠ 0 := sub_ne_zero.mpr h02
  have d12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have d10 : x1 - x0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d20 : x2 - x0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  refine ⟨?_, ?_⟩ <;> simp only [L0, L1, L2, p] <;>
    field_simp [d01, d02, d12, d10, d20, d21] <;> ring

/-- Neville's 3-node recursive interpolation equals the exact Lagrange quadratic everywhere. -/
theorem neville_3pt_exact {K : Type} [Field K]
    (x0 x1 x2 y0 y1 y2 x : K)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    let p01 := ((x - x1) * y0 - (x - x0) * y1) / (x0 - x1)
    let p12 := ((x - x2) * y1 - (x - x1) * y2) / (x1 - x2)
    let p012 := ((x - x2) * p01 - (x - x0) * p12) / (x0 - x2)
    let lag :=
      y0 * ((x - x1) * (x - x2) / ((x0 - x1) * (x0 - x2))) +
      y1 * ((x - x0) * (x - x2) / ((x1 - x0) * (x1 - x2))) +
      y2 * ((x - x0) * (x - x1) / ((x2 - x0) * (x2 - x1)))
    p012 = lag := by
  intro p01 p12 p012 lag
  have d01 : x0 - x1 ≠ 0 := sub_ne_zero.mpr h01
  have d02 : x0 - x2 ≠ 0 := sub_ne_zero.mpr h02
  have d12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have d10 : x1 - x0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d20 : x2 - x0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  simp only [p012, p01, p12, lag]
  field_simp [d01, d02, d12, d10, d20, d21]
  ring

/-- Second barycentric interpolation identity: weights cancel the nodal polynomial cleanly. -/
theorem barycentric_weights_sum_zero {K : Type} [Field K]
    (x0 x1 x2 : K) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    let w0 := 1 / ((x0 - x1) * (x0 - x2))
    let w1 := 1 / ((x1 - x0) * (x1 - x2))
    let w2 := 1 / ((x2 - x0) * (x2 - x1))
    w0 + w1 + w2 = 0 ∧ x0 * w0 + x1 * w1 + x2 * w2 = 0 ∧
    x0 ^ 2 * w0 + x1 ^ 2 * w1 + x2 ^ 2 * w2 = 1 := by
  intro w0 w1 w2
  have d01 : x0 - x1 ≠ 0 := sub_ne_zero.mpr h01
  have d02 : x0 - x2 ≠ 0 := sub_ne_zero.mpr h02
  have d12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have d10 : x1 - x0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d20 : x2 - x0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  refine ⟨?_, ?_, ?_⟩ <;> simp only [w0, w1, w2] <;>
    field_simp [d01, d02, d12, d10, d20, d21] <;> ring

/-- Clenshaw's backward recurrence for Chebyshev expansion `c0 T0 + c1 T1 + c2 T2 + c3 T3`. -/
theorem clenshaw_chebyshev_deg3 {R : Type} [CommRing R] (c0 c1 c2 c3 x : R) :
    let b3 := c3
    let b2 := c2 + 2 * x * b3
    let b1 := c1 + 2 * x * b2 - b3
    let val := c0 + x * b1 - b2
    val = c0 * 1 + c1 * x + c2 * (2 * x ^ 2 - 1) + c3 * (4 * x ^ 3 - 3 * x) := by
  intro b3 b2 b1 val
  simp only [val, b1, b2, b3]
  ring

/-- Clenshaw's backward recurrence for Chebyshev expansion up to `T_4`. -/
theorem clenshaw_chebyshev_deg4 {R : Type} [CommRing R] (c0 c1 c2 c3 c4 x : R) :
    let b4 := c4
    let b3 := c3 + 2 * x * b4
    let b2 := c2 + 2 * x * b3 - b4
    let b1 := c1 + 2 * x * b2 - b3
    let val := c0 + x * b1 - b2
    val = c0 * 1 + c1 * x + c2 * (2 * x ^ 2 - 1) +
      c3 * (4 * x ^ 3 - 3 * x) + c4 * (8 * x ^ 4 - 8 * x ^ 2 + 1) := by
  intro b4 b3 b2 b1 val
  simp only [val, b1, b2, b3, b4]
  ring
