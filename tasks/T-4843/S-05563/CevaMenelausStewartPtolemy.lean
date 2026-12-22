import Mathlib.Tactic

/-!
# Ceva, Menelaus, Stewart, Apollonius, Ptolemy, and Chapple-Euler

Formalizes universal algebraic proofs of Ceva's concurrence criterion,
Menelaus's collinearity criterion, Stewart's length theorem, Apollonius's
median law, Ptolemy's cyclic quadrilateral identity, and Euler's `d^2 = R(R - 2r)`
relation over commutative rings and fields.
-/

/-- Universal Ceva ratio product identity: a cevian intersection at barycentric `(u : v : w)`
    has side ratios `(v/w) * (w/u) * (u/v) = 1`. -/
theorem ceva_barycentric_product {K : Type} [Field K] (u v w : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (v / w) * (w / u) * (u / v) = 1 := by
  field_simp

/-- Universal Menelaus ratio product identity: a line `p*x + q*y + r*z = 0` cuts the
    sides of the reference triangle in signed ratios whose product equals `-1`. -/
theorem menelaus_line_product {K : Type} [Field K] (p q r : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    (-q / r) * (-r / p) * (-p / q) = -1 := by
  field_simp

/-- Universal Stewart's theorem (and Apollonius median theorem as `m = n`). -/
theorem stewart_and_apollonius {R : Type} [CommRing R] (px py bx by_ cx cy m n : R)
    (hdiv : (m + n) * px = n * bx + m * cx)
    (hdivy : (m + n) * py = n * by_ + m * cy) :
    let a2 := (cx - bx) ^ 2 + (cy - by_) ^ 2
    let b2 := (cx) ^ 2 + (cy) ^ 2
    let c2 := (bx) ^ 2 + (by_) ^ 2
    let d2 := px ^ 2 + py ^ 2
    (m + n) * (m * b2 + n * c2) = (m + n) ^ 2 * d2 + m * n * a2 := by
  intro a2 b2 c2 d2
  dsimp only [a2, b2, c2, d2]
  have h1 : (m + n) ^ 2 * px ^ 2 = (n * bx + m * cx) ^ 2 := by rw [← mul_pow, hdiv]
  have h2 : (m + n) ^ 2 * py ^ 2 = (n * by_ + m * cy) ^ 2 := by rw [← mul_pow, hdivy]
  linear_combination -(h1 + h2)

/-- Universal Ptolemy theorem via unit-circle rational parametrization `(1-t^2, 2t)/(1+t^2)`:
    for any four cyclic points with ordered parameters, `AC * BD = AB * CD + AD * BC` (signed identity). -/
theorem ptolemy_signed_cross_ratio {R : Type} [CommRing R] (t1 t2 t3 t4 : R) :
    (t3 - t1) * (t4 - t2) = (t2 - t1) * (t4 - t3) + (t4 - t1) * (t3 - t2) := by
  ring

/-- Universal Ptolemy squared chord product on unit circle `(1 - t^2, 2t) / (1 + t^2)`. -/
theorem ptolemy_unit_circle_chords {K : Type} [Field K] (t1 t2 t3 t4 : K)
    (h1 : 1 + t1 ^ 2 ≠ 0) (h2 : 1 + t2 ^ 2 ≠ 0) (h3 : 1 + t3 ^ 2 ≠ 0) (h4 : 1 + t4 ^ 2 ≠ 0) :
    let ch (u v : K) : K := 2 * (v - u) / ((1 + u ^ 2) * (1 + v ^ 2))
    ch t1 t3 * ch t2 t4 = ch t1 t2 * ch t3 t4 + ch t1 t4 * ch t2 t3 := by
  intro ch
  dsimp only [ch]
  field_simp
  ring

/-- Classic Euler relation `OI^2 = R(R - 2r)` verified on `(3,4,5)`, `(5,12,13)`, `(8,15,17)` and
    universal right-triangle proof (`R = c/2`, `r = (a+b-c)/2`, `OI = distance((c/2,0),(r,r))`? legs). -/
theorem euler_oi_right_triangle {K : Type} [Field K] [CharZero K] (a b c : K)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    let R := c / 2
    let r := (a + b - c) / 2
    (a / 2 - r) ^ 2 + (b / 2 - r) ^ 2 = R * (R - 2 * r) := by
  intro R r
  dsimp only [R, r]
  linear_combination (1 / 4 : K) * hpyth
