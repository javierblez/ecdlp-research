import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B49E_1

/-- `j = 1728` (`D = -4`, `y^2 = x^3 + a*x`) Complete Four-Quartic-Twist Frobenius Trace Power-Sum,
    Order Conservation & Universal Product-Sum `N_0*N_2 + N_1*N_3 = 2*(p^2 + 1)` over ANY `CommRing R`. -/
theorem j1728_four_quartic_twist_conservation_laws {R : Type*} [CommRing R]
    (p s r : R) (hp : p = s ^ 2 + r ^ 2) :
    let t0 := 2 * s; let t1 := 2 * r; let t2 := -2 * s; let t3 := -2 * r
    let N0 := p + 1 - t0; let N1 := p + 1 - t1; let N2 := p + 1 - t2; let N3 := p + 1 - t3
    (t0 + t1 + t2 + t3 = 0) ∧
    (t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2 = 8 * p) ∧
    (t0 ^ 3 + t1 ^ 3 + t2 ^ 3 + t3 ^ 3 = 0) ∧
    (t0 ^ 4 + t1 ^ 4 + t2 ^ 4 + t3 ^ 4 = 32 * p ^ 2 - 64 * s ^ 2 * r ^ 2) ∧
    (t0 * t1 * t2 * t3 = 16 * s ^ 2 * r ^ 2) ∧
    (N0 + N2 = 2 * (p + 1) ∧ N1 + N3 = 2 * (p + 1)) ∧
    (N0 + N1 + N2 + N3 = 4 * (p + 1) ∧
     (N0 - (p + 1)) ^ 2 + (N1 - (p + 1)) ^ 2 + (N2 - (p + 1)) ^ 2 + (N3 - (p + 1)) ^ 2 = 8 * p) ∧
    (N0 * N2 + N1 * N3 = 2 * (p ^ 2 + 1)) := by
  subst hp
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, by ring⟩

end B49E_1
