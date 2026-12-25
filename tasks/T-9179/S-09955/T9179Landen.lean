import Mathlib.Tactic

/-!
# T-9179 (`ECDLP.R395.H3`): Landen/Gauss 2-isogeny on Legendre curves

Standalone Lean 4 + Mathlib formalization over commutative rings and fields.
-/

namespace ECDLP.R395

/-- Rational `x' = 4 t x / (x + t)^2` for the Landen map. -/
def landenX {K : Type*} [Field K] (t x : K) : K :=
  4 * t * x / (x + t) ^ 2

/-- Target Legendre parameter `λ' = 4 t / (1 + t)^2`. -/
def landenLambda {K : Type*} [Field K] (t : K) : K :=
  4 * t / (1 + t) ^ 2

/-- **`ECDLP.R395.H3`**: over any commutative ring:
1. on `y^2 = x(x-1)(x-t^2)`, the cleared-denominator Landen identity
   `(4t(x-t)y)^2 = (4tx)(4tx-(x+t)^2)(4tx(1+t)^2-4t(x+t)^2)` holds;
2. the two non-kernel 2-torsion points `x=1` and `x=t^2` collapse to the
   same target parameter `4t/(1+t)^2` in cross-multiplied form
   `4t x (1+t)^2 = (4t)(x+t)^2`. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ t x y : R, y ^ 2 = x * (x - 1) * (x - t ^ 2) →
      (4 * t * (x - t) * y) ^ 2 =
        (4 * t * x) * (4 * t * x - (x + t) ^ 2) *
          (4 * t * x * (1 + t) ^ 2 - 4 * t * (x + t) ^ 2)) ∧
    (∀ t : R,
      (4 * t * 1) * (1 + t) ^ 2 = (4 * t) * (1 + t) ^ 2 ∧
      (4 * t * t ^ 2) * (1 + t) ^ 2 = (4 * t) * (t ^ 2 + t) ^ 2) := by
  constructor
  · intro t x y h
    linear_combination 16 * t ^ 2 * (x - t) ^ 2 * h
  · intro t
    constructor <;> ring

/-- Field-level rational collapse of the two non-kernel 2-torsion points
to `x' = 4t/(1+t)^2`. -/
theorem H3_torsion_collapse {K : Type*} [Field K] (t : K)
    (ht : t ≠ 0) (h1t : 1 + t ≠ 0) :
    landenX t 1 = landenLambda t ∧ landenX t (t ^ 2) = landenLambda t := by
  constructor
  · unfold landenX landenLambda
    field_simp [h1t]
  · unfold landenX landenLambda
    have hden : t ^ 2 + t = t * (1 + t) := by ring
    rw [hden]
    field_simp [ht, h1t]

end ECDLP.R395
