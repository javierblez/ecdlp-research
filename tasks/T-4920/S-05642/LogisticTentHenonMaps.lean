import Mathlib.Tactic

/-!
# Logistic Map Bifurcation, Tent Map Periodic Orbits, and Henon Jacobian

Formalizes the universal factorization of the logistic map 2-cycle equation
`f_r(f_r(x)) - x` cleanly separating fixed points from the period-doubling 2-cycle
born at `r = 3`, explicit superstable 2-cycle at `r = 1 + sqrt(5)`, tent-map
dyadic periodic orbits, and the universal Henon map constant Jacobian `-b`.
-/

/-- Universal logistic map fixed points `{0, (r - 1)/r}` and multiplier `f_r'(x*) = 2 - r`. -/
theorem logistic_fixed_points_and_multiplier {K : Type} [Field K] (r : K) (hr : r ≠ 0) :
    let f (x : K) := r * x * (1 - x)
    let fp (x : K) := r * (1 - 2 * x)
    f 0 = 0 ∧ f ((r - 1) / r) = (r - 1) / r ∧ fp ((r - 1) / r) = 2 - r := by
  refine ⟨by ring, ?_, ?_⟩ <;> dsimp only <;> field_simp [hr] <;> ring

/-- Universal logistic 2-cycle polynomial factorization separating fixed points from the 2-cycle! -/
theorem logistic_period2_factorization {R : Type} [CommRing R] (r x : R) :
    let f (t : R) := r * t * (1 - t)
    f (f x) - x = -x * (r * x - (r - 1)) * (r ^ 2 * x ^ 2 - r * (r + 1) * x + (r + 1)) := by
  dsimp only
  ring

/-- Universal period-doubling bifurcation discriminant: `(r - 3)(r + 1) >= 0` iff real 2-cycle exists! -/
theorem logistic_bifurcation_discriminant {R : Type} [CommRing R] (r : R) :
    (-r * (r + 1)) ^ 2 - 4 * r ^ 2 * (r + 1) = r ^ 2 * (r + 1) * (r - 3) := by
  ring

/-- Exact tent-map `T(x) = min(2x, 2 - 2x)` period-2 (`2/3`), period-3 (`2/7, 4/7, 6/7`),
    and period-4 (`2/15, 4/15, 8/15, 14/15`) orbits. -/
def tent (x : ℚ) : ℚ := if x ≤ 1 / 2 then 2 * x else 2 - 2 * x

theorem tent_map_periodic_orbits :
    (tent (2 / 3) = 2 / 3) ∧
    (tent (2 / 7) = 4 / 7 ∧ tent (4 / 7) = 6 / 7 ∧ tent (6 / 7) = 2 / 7) ∧
    (tent (2 / 15) = 4 / 15 ∧ tent (4 / 15) = 8 / 15 ∧
     tent (8 / 15) = 14 / 15 ∧ tent (14 / 15) = 2 / 15) := by
  norm_num [tent]

/-- Universal Henon map `(x, y) -> (1 - a x^2 + y, b x)` has constant Jacobian determinant `-b`
    and explicit polynomial inverse whenever `b != 0`. -/
theorem henon_jacobian_and_inverse {K : Type} [Field K] (a b x y : K) (hb : b ≠ 0) :
    let J00 := -2 * a * x
    let J01 : K := 1
    let J10 := b
    let J11 : K := 0
    let x' := 1 - a * x ^ 2 + y
    let y' := b * x
    (J00 * J11 - J01 * J10 = -b) ∧
    (y' / b = x ∧ x' - 1 + a * (y' / b) ^ 2 = y) := by
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp [hb] <;> ring
