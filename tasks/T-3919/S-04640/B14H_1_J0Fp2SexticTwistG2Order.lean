import Mathlib.Tactic.Ring

namespace B14H_1

def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Exact `F_{p^2}` Frobenius squaring `π^2 = (c^2 - d^2) + (2*c*d - d^2)*ω` for `j = 0` curves:
    proves `N(π^2) = p^2`, `Tr(π^2) = t^2 - 2*p`, exact `G_2` sextic-twist order formulas
    `2 * #E'(F_{p^2}) = 2*(p^2 + 1) + (t^2 - 2*p) ± 3*t*y`, and 6-twist sum `6*(p^2 + 1)`. -/
theorem j0_fp2_frobenius_and_g2_twists (c d : ℤ) :
    let p := eNorm c d
    let t := 2 * c - d
    let y := d
    let c2 := c ^ 2 - d ^ 2
    let d2 := 2 * c * d - d ^ 2
    (eNorm c2 d2 = p ^ 2) ∧
    (2 * c2 - d2 = t ^ 2 - 2 * p) ∧
    (2 * eNorm c2 (d2 - 1) = 2 * (p ^ 2 + 1) + (t ^ 2 - 2 * p) - 3 * t * y) ∧
    (2 * eNorm (c2 + 1) (d2 + 1) = 2 * (p ^ 2 + 1) + (t ^ 2 - 2 * p) + 3 * t * y) ∧
    (eNorm (c2 - 1) d2 + eNorm (c2 + 1) d2 +
     eNorm c2 (d2 - 1) + eNorm c2 (d2 + 1) +
     eNorm (c2 - 1) (d2 - 1) + eNorm (c2 + 1) (d2 + 1) = 6 * (p ^ 2 + 1)) := by
  unfold eNorm
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

end B14H_1
