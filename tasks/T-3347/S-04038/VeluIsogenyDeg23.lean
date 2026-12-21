import Mathlib.Tactic

/-!
# Exact Vélu 2-Isogeny and 3-Isogeny Curve-Preserving Rational Maps (D-07)

Original Lean 4 + Mathlib formalization of Vélu's explicit degree-2 and degree-3
isogeny maps on short Weierstrass elliptic curves `E : y^2 = x^3 + a*x + b`
over any `CommRing R` / `Field F`, forming the algebraic step kernel of isogeny-graph
walks and modular curve evaluations:

1. `velu2_preserves_curve_cleared`: for a 2-torsion abscissa `x0` satisfying
   `x0^3 + a*x0 + b = 0`, setting `t = 3*x0^2 + a`, `a' = a - 5*t`, `b' = b - 7*x0*t`,
   and `d = x - x0`, the cleared-denominator Vélu 2-isogeny coordinates satisfy
   `d^2 * (y * (d^2 - t))^2 = (x*d + t)^3 * d^3 + a'*(x*d + t)*d^5 + b'*d^6`.
2. `velu2_preserves_curve_field`: over any `Field F` with `x ≠ x0`, the rational map
   `(X, Y) = (x + t/(x - x0), y*(1 - t/(x - x0)^2))` lands on `Y^2 = X^3 + a'*X + b'`.
3. `velu2_odd_in_y`: negation equivariance `velu2YNum a x0 x (-y) = -velu2YNum a x0 x y`.
4. `velu3_preserves_curve_cleared`: for a 3-torsion abscissa `x0` satisfying the
   3-division polynomial `3*x0^4 + 6*a*x0^2 + 12*b*x0 - a^2 = 0`, setting
   `t = 6*x0^2 + 2*a`, `u = 4*(x0^3 + a*x0 + b)`, `w = u + x0*t`,
   `a' = a - 5*t`, `b' = b - 7*w`, and `d = x - x0`, the cleared-denominator
   Vélu 3-isogeny satisfies
   `(y * (d^3 - t*d - 2*u))^2 = (x*d^2 + t*d + u)^3 + a'*(x*d^2 + t*d + u)*d^4 + b'*d^6`.
5. `velu3_preserves_curve_field`: over any `Field F` with `x ≠ x0`, the rational map
   `(X, Y) = (x + t/(x - x0) + u/(x - x0)^2, y*(1 - t/(x - x0)^2 - 2*u/(x - x0)^3))`
   lands on `Y^2 = X^3 + a'*X + b'`.
6. `velu3_odd_in_y`: negation equivariance `velu3YNum a b x0 x (-y) = -velu3YNum a b x0 x y`.
-/

namespace VeluIsogenyDeg23

/-- Vélu 2-isogeny `Y` numerator with denominator `(x - x0)^2`. -/
def velu2YNum {R : Type*} [CommRing R] (a x0 x y : R) : R :=
  let t := 3 * x0 ^ 2 + a
  y * ((x - x0) ^ 2 - t)

/-- Vélu 3-isogeny `Y` numerator with denominator `(x - x0)^3`. -/
def velu3YNum {R : Type*} [CommRing R] (a b x0 x y : R) : R :=
  let t := 6 * x0 ^ 2 + 2 * a
  let u := 4 * (x0 ^ 3 + a * x0 + b)
  let d := x - x0
  y * (d ^ 3 - t * d - 2 * u)

/-- **1. Cleared-denominator Vélu 2-isogeny preserves the Weierstrass equation**. -/
theorem velu2_preserves_curve_cleared {R : Type*} [CommRing R]
    {a b x0 x y : R}
    (h2 : x0 ^ 3 + a * x0 + b = 0)
    (hc : y ^ 2 = x ^ 3 + a * x + b) :
    let t := 3 * x0 ^ 2 + a
    let a' := a - 5 * t
    let b' := b - 7 * x0 * t
    let d := x - x0
    d ^ 2 * (y * (d ^ 2 - t)) ^ 2 =
      (x * d + t) ^ 3 * d ^ 3 + a' * (x * d + t) * d ^ 5 + b' * d ^ 6 := by
  dsimp only
  linear_combination
    (x - x0) ^ 2 * ((x - x0) ^ 2 - (3 * x0 ^ 2 + a)) ^ 2 * hc +
    ((x - x0) ^ 2 * ((x - x0) ^ 2 - (3 * x0 ^ 2 + a)) ^ 2 - (x - x0) ^ 6) * h2

/-- **2. Vélu 2-isogeny rational map lands on the target curve** over any field (`x ≠ x0`). -/
theorem velu2_preserves_curve_field {F : Type*} [Field F]
    {a b x0 x y : F}
    (h2 : x0 ^ 3 + a * x0 + b = 0)
    (hc : y ^ 2 = x ^ 3 + a * x + b)
    (hne : x ≠ x0) :
    let t := 3 * x0 ^ 2 + a
    let a' := a - 5 * t
    let b' := b - 7 * x0 * t
    let X := x + t / (x - x0)
    let Y := y * (1 - t / (x - x0) ^ 2)
    Y ^ 2 = X ^ 3 + a' * X + b' := by
  dsimp only
  have hd : x - x0 ≠ 0 := sub_ne_zero.mpr hne
  have hcl := velu2_preserves_curve_cleared h2 hc
  dsimp only at hcl
  apply mul_left_cancel₀ (pow_ne_zero 6 hd)
  have hL : (x - x0) ^ 6 * (y * (1 - (3 * x0 ^ 2 + a) / (x - x0) ^ 2)) ^ 2 =
      (x - x0) ^ 2 * (y * ((x - x0) ^ 2 - (3 * x0 ^ 2 + a))) ^ 2 := by
    field_simp [hd]
  have hR : (x - x0) ^ 6 *
      ((x + (3 * x0 ^ 2 + a) / (x - x0)) ^ 3 +
        (a - 5 * (3 * x0 ^ 2 + a)) * (x + (3 * x0 ^ 2 + a) / (x - x0)) +
        (b - 7 * x0 * (3 * x0 ^ 2 + a))) =
      (x * (x - x0) + (3 * x0 ^ 2 + a)) ^ 3 * (x - x0) ^ 3 +
        (a - 5 * (3 * x0 ^ 2 + a)) * (x * (x - x0) + (3 * x0 ^ 2 + a)) * (x - x0) ^ 5 +
        (b - 7 * x0 * (3 * x0 ^ 2 + a)) * (x - x0) ^ 6 := by
    field_simp [hd]
  rw [hL, hR]
  exact hcl

/-- **3. Negation equivariance of Vélu 2-isogeny**. -/
theorem velu2_odd_in_y {R : Type*} [CommRing R] (a x0 x y : R) :
    velu2YNum a x0 x (-y) = -velu2YNum a x0 x y := by
  unfold velu2YNum; ring

/-- **4. Cleared-denominator Vélu 3-isogeny preserves the Weierstrass equation**. -/
theorem velu3_preserves_curve_cleared {R : Type*} [CommRing R]
    {a b x0 x y : R}
    (h3 : 3 * x0 ^ 4 + 6 * a * x0 ^ 2 + 12 * b * x0 - a ^ 2 = 0)
    (hc : y ^ 2 = x ^ 3 + a * x + b) :
    let t := 6 * x0 ^ 2 + 2 * a
    let u := 4 * (x0 ^ 3 + a * x0 + b)
    let w := u + x0 * t
    let a' := a - 5 * t
    let b' := b - 7 * w
    let d := x - x0
    (y * (d ^ 3 - t * d - 2 * u)) ^ 2 =
      (x * d ^ 2 + t * d + u) ^ 3 + a' * (x * d ^ 2 + t * d + u) * d ^ 4 + b' * d ^ 6 := by
  dsimp only
  let t := 6 * x0 ^ 2 + 2 * a
  let u := 4 * (x0 ^ 3 + a * x0 + b)
  let d := x - x0
  linear_combination
    (d ^ 3 - t * d - 2 * u) ^ 2 * hc +
    (3 * u * d ^ 2 + 2 * t * d ^ 3 - 6 * d ^ 5) * h3

/-- **5. Vélu 3-isogeny rational map lands on the target curve** over any field (`x ≠ x0`). -/
theorem velu3_preserves_curve_field {F : Type*} [Field F]
    {a b x0 x y : F}
    (h3 : 3 * x0 ^ 4 + 6 * a * x0 ^ 2 + 12 * b * x0 - a ^ 2 = 0)
    (hc : y ^ 2 = x ^ 3 + a * x + b)
    (hne : x ≠ x0) :
    let t := 6 * x0 ^ 2 + 2 * a
    let u := 4 * (x0 ^ 3 + a * x0 + b)
    let w := u + x0 * t
    let a' := a - 5 * t
    let b' := b - 7 * w
    let X := x + t / (x - x0) + u / (x - x0) ^ 2
    let Y := y * (1 - t / (x - x0) ^ 2 - 2 * u / (x - x0) ^ 3)
    Y ^ 2 = X ^ 3 + a' * X + b' := by
  dsimp only
  have hd : x - x0 ≠ 0 := sub_ne_zero.mpr hne
  have hcl := velu3_preserves_curve_cleared h3 hc
  dsimp only at hcl
  apply mul_left_cancel₀ (pow_ne_zero 6 hd)
  have hL : (x - x0) ^ 6 *
      (y * (1 - (6 * x0 ^ 2 + 2 * a) / (x - x0) ^ 2 -
        2 * (4 * (x0 ^ 3 + a * x0 + b)) / (x - x0) ^ 3)) ^ 2 =
      (y * ((x - x0) ^ 3 - (6 * x0 ^ 2 + 2 * a) * (x - x0) -
        2 * (4 * (x0 ^ 3 + a * x0 + b)))) ^ 2 := by
    field_simp [hd]
  have hR : (x - x0) ^ 6 *
      ((x + (6 * x0 ^ 2 + 2 * a) / (x - x0) + (4 * (x0 ^ 3 + a * x0 + b)) / (x - x0) ^ 2) ^ 3 +
        (a - 5 * (6 * x0 ^ 2 + 2 * a)) *
          (x + (6 * x0 ^ 2 + 2 * a) / (x - x0) + (4 * (x0 ^ 3 + a * x0 + b)) / (x - x0) ^ 2) +
        (b - 7 * (4 * (x0 ^ 3 + a * x0 + b) + x0 * (6 * x0 ^ 2 + 2 * a)))) =
      (x * (x - x0) ^ 2 + (6 * x0 ^ 2 + 2 * a) * (x - x0) + 4 * (x0 ^ 3 + a * x0 + b)) ^ 3 +
        (a - 5 * (6 * x0 ^ 2 + 2 * a)) *
          (x * (x - x0) ^ 2 + (6 * x0 ^ 2 + 2 * a) * (x - x0) + 4 * (x0 ^ 3 + a * x0 + b)) *
          (x - x0) ^ 4 +
        (b - 7 * (4 * (x0 ^ 3 + a * x0 + b) + x0 * (6 * x0 ^ 2 + 2 * a))) * (x - x0) ^ 6 := by
    field_simp [hd]
  rw [hL, hR]
  exact hcl

/-- **6. Negation equivariance of Vélu 3-isogeny**. -/
theorem velu3_odd_in_y {R : Type*} [CommRing R] (a b x0 x y : R) :
    velu3YNum a b x0 x (-y) = -velu3YNum a b x0 x y := by
  unfold velu3YNum; ring

end VeluIsogenyDeg23
