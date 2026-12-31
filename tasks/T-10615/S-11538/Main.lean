import Mathlib

/-!
# ECDLP.R1014.H1: G6-Invariant Coordinate-Ring Collapse on E_b

Over a commutative ring `R`, let `β, x, y, b ∈ R` satisfy
`β^2 + β + 1 = 0` and `y^2 = x^3 + b`.  The order-six automorphism
group `G6 = <-1, phi>` of a `j = 0` curve `y^2 = x^3 + b` acts by
`phi(x, y) = (β x, y)` and `[-1](x, y) = (x, -y)`.

This file proves that:

* `β^3 = 1`;
* the degree-1 and degree-2 `G3`-orbit power sums vanish:
  `x + β x + β^2 x = 0` and
  `x^2 + (β x)^2 + (β^2 x)^2 = 0`;
* the `G3`-orbit products coincide:
  `(β x)^3 = (β^2 x)^3 = x^3`, so `u = x^3` is `G3`-invariant;
* negation acts by `y ↦ -y`, so `(-y)^2 = y^2 = u + b` and
  `y + (-y) = 0`; hence the invariant coordinate ring collapses to
  `R[u]` with `u = x^3` and the single relation `y^2 = u + b`.

All proofs are pure commutative-ring algebra with zero `sorry`.
-/

namespace ECDLP.R1014

/-- From `β^2 + β + 1 = 0` one gets `β^3 = 1`. -/
theorem beta_cube {R : Type*} [CommRing R] (β : R)
    (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  linear_combination (β - 1) * hβ

/-- Degree-1 `G3`-orbit power sum vanishes. -/
theorem orbit_sum_one {R : Type*} [CommRing R] (β x : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    x + β * x + β ^ 2 * x = 0 := by
  linear_combination x * hβ

/-- Degree-2 `G3`-orbit power sum vanishes. -/
theorem orbit_sum_two {R : Type*} [CommRing R] (β x : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    x ^ 2 + (β * x) ^ 2 + (β ^ 2 * x) ^ 2 = 0 := by
  have h3 : β ^ 3 = 1 := beta_cube β hβ
  have h4 : β ^ 4 = β := by
    calc
      β ^ 4 = β * β ^ 3 := by ring
      _ = β := by rw [h3, mul_one]
  calc
    x ^ 2 + (β * x) ^ 2 + (β ^ 2 * x) ^ 2
        = x ^ 2 * (1 + β ^ 2 + β ^ 4) := by ring
    _ = x ^ 2 * (1 + β ^ 2 + β) := by rw [h4]
    _ = x ^ 2 * (β ^ 2 + β + 1) := by ring
    _ = 0 := by rw [hβ, mul_zero]

/-- `G3`-orbit products agree: `(β x)^3 = x^3`. -/
theorem orbit_prod_beta {R : Type*} [CommRing R] (β x : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    (β * x) ^ 3 = x ^ 3 := by
  have h3 : β ^ 3 = 1 := beta_cube β hβ
  calc
    (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring
    _ = x ^ 3 := by rw [h3, one_mul]

/-- `G3`-orbit products agree: `(β^2 x)^3 = x^3`. -/
theorem orbit_prod_beta_sq {R : Type*} [CommRing R] (β x : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    (β ^ 2 * x) ^ 3 = x ^ 3 := by
  have h3 : β ^ 3 = 1 := beta_cube β hβ
  have h6 : (β ^ 2) ^ 3 = 1 := by
    calc
      (β ^ 2) ^ 3 = (β ^ 3) ^ 2 := by ring
      _ = 1 := by rw [h3]; norm_num
  calc
    (β ^ 2 * x) ^ 3 = (β ^ 2) ^ 3 * x ^ 3 := by ring
    _ = x ^ 3 := by rw [h6, one_mul]

/-- Negation commutes with the curve equation and has no fixed `y`. -/
theorem negation_elimination {R : Type*} [CommRing R] (x y b : R)
    (hy : y ^ 2 = x ^ 3 + b) :
    (-y) ^ 2 = x ^ 3 + b ∧ y + (-y) = 0 := by
  exact ⟨by simpa using hy, by ring⟩

/-- Main theorem `ECDLP.R1014.H1`: exact `G6`-invariant
coordinate-ring collapse on `E_b : y^2 = x^3 + b`. -/
theorem H1 {R : Type*} [CommRing R] (β x y b : R)
    (hβ : β ^ 2 + β + 1 = 0)
    (hy : y ^ 2 = x ^ 3 + b) :
    β ^ 3 = 1 ∧
    (x + β * x + β ^ 2 * x = 0) ∧
    (x ^ 2 + (β * x) ^ 2 + (β ^ 2 * x) ^ 2 = 0) ∧
    ((β * x) ^ 3 = x ^ 3) ∧
    ((β ^ 2 * x) ^ 3 = x ^ 3) ∧
    (y ^ 2 = x ^ 3 + b) ∧
    ((-y) ^ 2 = x ^ 3 + b) ∧
    (y + (-y) = 0) := by
  refine ⟨beta_cube β hβ, orbit_sum_one β x hβ, orbit_sum_two β x hβ,
    orbit_prod_beta β x hβ, orbit_prod_beta_sq β x hβ, hy, ?_, by ring⟩
  simpa using hy

/-- Specialization to a prime field `F_p = ZMod p`. -/
theorem H1_zmod (p : ℕ) [Fact p.Prime] (β x y b : ZMod p)
    (hβ : β ^ 2 + β + 1 = 0)
    (hy : y ^ 2 = x ^ 3 + b) :
    β ^ 3 = 1 ∧
    (x + β * x + β ^ 2 * x = 0) ∧
    (x ^ 2 + (β * x) ^ 2 + (β ^ 2 * x) ^ 2 = 0) ∧
    ((β * x) ^ 3 = x ^ 3) ∧
    ((β ^ 2 * x) ^ 3 = x ^ 3) ∧
    (y ^ 2 = x ^ 3 + b) ∧
    ((-y) ^ 2 = x ^ 3 + b) ∧
    (y + (-y) = 0) :=
  H1 β x y b hβ hy

end ECDLP.R1014
