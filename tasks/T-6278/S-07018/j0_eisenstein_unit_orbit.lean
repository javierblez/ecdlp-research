import Mathlib.Tactic

/-- Multiplication by the Eisenstein unit `w`, where `w^2 + w + 1 = 0`. -/
def mulW (a b : ℤ) : ℤ × ℤ := (-b, a - b)

/-- The `mu_3` orbit of `(a, b)` has period 3, and the Eisenstein norm is constant on that orbit. -/
theorem j0_eisenstein_unit_orbit {R : Type*} [CommRing R] (a b : R) :
    let step := fun p : R × R => (-p.2, p.1 - p.2)
    let p1 := step (a, b)
    let p2 := step p1
    let p3 := step p2
    p3 = (a, b) ∧
      p1.1 ^ 2 - p1.1 * p1.2 + p1.2 ^ 2 = a ^ 2 - a * b + b ^ 2 ∧
      p2.1 ^ 2 - p2.1 * p2.2 + p2.2 ^ 2 = a ^ 2 - a * b + b ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> ring
  · ring
  · ring
