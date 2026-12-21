import Mathlib.Tactic.Ring

namespace B09H_1

/-- `j = 0` division polynomials `ψ_3(x)`, `ψ_4_factor(x)`, and `ψ_5(x)` on `y^2 = x^3 + b`. -/
def j0Psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x ^ 4 + 12 * b * x

def j0Psi4Factor {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

def j0Psi5 {R : Type*} [CommRing R] (b x : R) : R :=
  5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4

/-- Exact `φ`-covariance of `j = 0` division polynomials (`w^3 = 1`):
    `ψ_3(w*x) = w * ψ_3(x)`, `ψ_4_factor(w*x) = ψ_4_factor(x)`, and `ψ_5(w*x) = ψ_5(x)`,
    certifying that `φ(x, y) = (w*x, y)` stabilizes the 3-, 4-, and 5-torsion loci. -/
theorem j0_divpoly_phi_covariance {R : Type*} [CommRing R] (b w x : R) (hw : w ^ 3 = 1) :
    j0Psi3 b (w * x) = w * j0Psi3 b x ∧
    j0Psi4Factor b (w * x) = j0Psi4Factor b x ∧
    j0Psi5 b (w * x) = j0Psi5 b x := by
  unfold j0Psi3 j0Psi4Factor j0Psi5
  have hw6 : w ^ 6 = 1 := by calc w ^ 6 = (w ^ 3) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hw]
    _ = 1 := by ring
  have hw9 : w ^ 9 = 1 := by calc w ^ 9 = (w ^ 3) ^ 3 := by ring
    _ = 1 ^ 3 := by rw [hw]
    _ = 1 := by ring
  have hw12 : w ^ 12 = 1 := by calc w ^ 12 = (w ^ 3) ^ 4 := by ring
    _ = 1 ^ 4 := by rw [hw]
    _ = 1 := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc 3 * (w * x) ^ 4 + 12 * b * (w * x)
        = w * (3 * w ^ 3 * x ^ 4 + 12 * b * x) := by ring
      _ = w * (3 * 1 * x ^ 4 + 12 * b * x) := by rw [hw]
      _ = w * (3 * x ^ 4 + 12 * b * x) := by ring
  · calc (w * x) ^ 6 + 20 * b * (w * x) ^ 3 - 8 * b ^ 2
        = w ^ 6 * x ^ 6 + 20 * b * w ^ 3 * x ^ 3 - 8 * b ^ 2 := by ring
      _ = 1 * x ^ 6 + 20 * b * 1 * x ^ 3 - 8 * b ^ 2 := by rw [hw6, hw]
      _ = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by ring
  · calc 5 * (w * x) ^ 12 + 380 * b * (w * x) ^ 9 - 240 * b ^ 2 * (w * x) ^ 6 -
          1600 * b ^ 3 * (w * x) ^ 3 - 256 * b ^ 4
        = 5 * w ^ 12 * x ^ 12 + 380 * b * w ^ 9 * x ^ 9 - 240 * b ^ 2 * w ^ 6 * x ^ 6 -
          1600 * b ^ 3 * w ^ 3 * x ^ 3 - 256 * b ^ 4 := by ring
      _ = 5 * 1 * x ^ 12 + 380 * b * 1 * x ^ 9 - 240 * b ^ 2 * 1 * x ^ 6 -
          1600 * b ^ 3 * 1 * x ^ 3 - 256 * b ^ 4 := by rw [hw12, hw9, hw6, hw]
      _ = 5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4 := by ring

end B09H_1
