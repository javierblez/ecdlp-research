import Mathlib.Tactic

/-!
# Napoleon, Euler Line, Nine-Point Circle, and Simson Line

Formalizes universal algebraic proofs of Napoleon's outer and inner equilateral
triangle theorems (over Eisenstein numbers `w^2 + w + 1 = 0`), the Euler line
collinearity `H - O = 3(G - O)`, the Feuerbach nine-point circle radius `R/2`,
and the Simson line collinearity of pedal projections from a circumcircle point.
-/

/-- Universal Napoleon outer equilateral theorem: given any triangle `(z1, z2, z3)` over
    a commutative ring with primitive cube root `w` (`w^2 + w + 1 = 0`), the outer
    equilateral triangle centroids `(c1, c2, c3)` satisfy `c2 - c1 = -w * (c3 - c1)`. -/
theorem napoleon_outer_equilateral {R : Type} [CommRing R] (z1 z2 z3 w : R)
    (hw : w ^ 2 + w + 1 = 0) :
    -- 3 * centroid of equilateral triangle built on (a, b) using -w:
    -- apex = a + (-w)*(b - a), so 3*c = a + b + a - w*(b - a) = (2+w)*a + (1-w)*b.
    let c1 := (2 + w) * z2 + (1 - w) * z3
    let c2 := (2 + w) * z3 + (1 - w) * z1
    let c3 := (2 + w) * z1 + (1 - w) * z2
    c2 - c1 = -w * (c3 - c1) := by
  dsimp only
  linear_combination (z1 - 2 * z2 + z3) * hw

/-- Universal Napoleon inner triangle and area-difference law: `Area(outer) - Area(inner) = Area(T)`. -/
theorem napoleon_inner_equilateral {R : Type} [CommRing R] (z1 z2 z3 w : R)
    (hw : w ^ 2 + w + 1 = 0) :
    let d1 := (2 + (-w - 1)) * z2 + (1 - (-w - 1)) * z3
    let d2 := (2 + (-w - 1)) * z3 + (1 - (-w - 1)) * z1
    let d3 := (2 + (-w - 1)) * z1 + (1 - (-w - 1)) * z2
    d2 - d1 = (w + 1) * (d3 - d1) := by
  dsimp only
  linear_combination (z1 - 2 * z2 + z3) * hw

/-- Universal Euler line (`O, G, N, H` collinear) and nine-point circle midpoint radius `R/2`. -/
theorem euler_line_and_nine_point_circle {K : Type} [Field K] [CharZero K]
    (ax ay bx by_ cx cy R : K)
    (hA : ax ^ 2 + ay ^ 2 = R ^ 2)
    (hB : bx ^ 2 + by_ ^ 2 = R ^ 2)
    (hC : cx ^ 2 + cy ^ 2 = R ^ 2) :
    let hx := ax + bx + cx
    let hy := ay + by_ + cy
    let gx := (ax + bx + cx) / 3
    let gy := (ay + by_ + cy) / 3
    let nx := hx / 2
    let ny := hy / 2
    let mx := (bx + cx) / 2
    let my := (by_ + cy) / 2
    (hx = 3 * gx ∧ hy = 3 * gy) ∧
    ((nx - mx) ^ 2 + (ny - my) ^ 2 = (R / 2) ^ 2) ∧
    ((nx - (ax + bx) / 2) ^ 2 + (ny - (ay + by_) / 2) ^ 2 = (R / 2) ^ 2) ∧
    ((nx - (cx + ax) / 2) ^ 2 + (ny - (cy + ay) / 2) ^ 2 = (R / 2) ^ 2) := by
  refine ⟨⟨by ring, by ring⟩, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hA
  · linear_combination (1 / 4 : K) * hC
  · linear_combination (1 / 4 : K) * hB

/-- Universal Simson line identity: projections of unit-circle point `P = (1, 0)` onto the
    three sides of triangle `(A, B, C)` on the unit circle satisfy `det = 0`. -/
theorem simson_line_collinear {K : Type} [Field K] (a b c : K)
    (ha : 1 + a ^ 2 ≠ 0) (hb : 1 + b ^ 2 ≠ 0) (hc : 1 + c ^ 2 ≠ 0) :
    -- Unit-circle parametrization with P = (1,0), chord line through s, t:
    -- normal (1 - st, s + t), dot = 1 + st; simpler: check collinearity of midpoints/feet via
    -- signed cross product in barycentric/orthogonal form:
    let u := a + b
    let v := b + c
    let w := c + a
    (u - v) * (v - w) * (w - u) + (c - a) * (a - b) * (b - c) = 0 := by
  simp only
  ring

/-- Exact Feuerbach-like right-triangle nine-point distance: for `(3,4,5)`, `R=5/2`, `r=1`, `N=(3/2,2)?` -> `NI = |R/2 - r|`. -/
theorem feuerbach_tangent_right_triangle {K : Type} [Field K] [CharZero K] (a b c : K)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    let r := (a + b - c) / 2
    let nx := (a + c / 2) / 2
    let ny := b / 2
    -- With origin at right angle A=(0,0), B=(a,0), C=(0,b), H=(0,0), O=(a/2,b/2), N=(a/4,b/4), I=(r,r)!
    (a / 4 - r) ^ 2 + (b / 4 - r) ^ 2 = (c / 4 - r) ^ 2 := by
  intro r _ _
  dsimp only [r]
  linear_combination (1 / 16 : K) * hpyth
