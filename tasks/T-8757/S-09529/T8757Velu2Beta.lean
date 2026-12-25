import Mathlib.Tactic

/-!
# T-8757 (`ECDLP.R411J0.H3`): beta-conjugate 2-torsion invariance for Velu 2-isogenies

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R411J0`.
-/

namespace ECDLP.R411J0

/-- Codomain coefficient `A' = -15 c^2`. -/
def A' {R : Type*} [CommRing R] (c : R) : R := -15 * c ^ 2

/-- Codomain coefficient `B' = 22 c^3`. -/
def B' {R : Type*} [CommRing R] (c : R) : R := 22 * c ^ 3

/-- Codomain discriminant `D' = 4 A'^3 + 27 B'^2`. -/
def D' {R : Type*} [CommRing R] (c : R) : R :=
  4 * (A' c) ^ 3 + 27 * (B' c) ^ 2

/-- `beta^2 + beta + 1 = 0` implies `beta^3 = 1`. -/
theorem beta_cube_of_quadratic {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

/-- `beta^3 = 1` implies `beta^6 = 1`. -/
theorem beta_sixth_eq_one {R : Type*} [CommRing R] (beta : R)
    (h3 : beta ^ 3 = 1) : beta ^ 6 = 1 := by
  calc
    beta ^ 6 = (beta ^ 3) ^ 2 := by ring
    _ = 1 := by rw [h3, one_pow]

/-- Exact discriminant formula `D' = -432 c^6`. -/
theorem D'_formula {R : Type*} [CommRing R] (c : R) :
    D' c = -432 * c ^ 6 := by
  unfold D' A' B'
  ring

/-- Rotating `c -> beta c` preserves `c^3`, preserves `B'`, scales
`A'` by `beta^2`, and leaves `D'` invariant. -/
theorem beta_conjugate_invariance {R : Type*} [CommRing R]
    (c beta : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    (beta * c) ^ 3 = c ^ 3 ∧
      B' (beta * c) = B' c ∧
      A' (beta * c) = beta ^ 2 * A' c ∧
      D' (beta * c) = D' c ∧
      D' c = -432 * c ^ 6 ∧
      D' (beta * c) = -432 * c ^ 6 := by
  have h3 : beta ^ 3 = 1 := beta_cube_of_quadratic beta hbeta
  have h6 : beta ^ 6 = 1 := beta_sixth_eq_one beta h3
  have hc3 : (beta * c) ^ 3 = c ^ 3 := by
    calc
      (beta * c) ^ 3 = beta ^ 3 * c ^ 3 := by ring
      _ = c ^ 3 := by rw [h3, one_mul]
  have hB : B' (beta * c) = B' c := by
    unfold B'
    rw [hc3]
  have hA : A' (beta * c) = beta ^ 2 * A' c := by
    unfold A'
    ring
  have hD : D' (beta * c) = D' c := by
    rw [D'_formula (beta * c), D'_formula c]
    calc
      -432 * (beta * c) ^ 6 = -432 * (beta ^ 6 * c ^ 6) := by ring
      _ = -432 * c ^ 6 := by rw [h6, one_mul]
  exact ⟨hc3, hB, hA, hD, D'_formula c, by rw [hD, D'_formula c]⟩

/-- **T-8757 target theorem `ECDLP.R411J0.H3`**. -/
theorem H3 {R : Type*} [CommRing R] (c beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (beta * c) ^ 3 = c ^ 3 ∧
      B' (beta * c) = B' c ∧
      A' (beta * c) = beta ^ 2 * A' c ∧
      D' (beta * c) = D' c ∧
      D' c = -432 * c ^ 6 ∧
      D' (beta * c) = -432 * c ^ 6 :=
  beta_conjugate_invariance c beta hbeta

end ECDLP.R411J0
