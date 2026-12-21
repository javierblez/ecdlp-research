import Mathlib.Tactic.Ring

namespace B14C_1

/-- Brier-Joye (PKC 2002) unified slope numerator `N(x1, x2) = x1^2 + x1*x2 + x2^2 + a` and
    denominator `D(y1, y2) = y1 + y2` unifying point addition and doubling without branching. -/
def bjNum {R : Type*} [CommRing R] (a x1 x2 : R) : R := x1 ^ 2 + x1 * x2 + x2 ^ 2 + a
def bjDen {R : Type*} [CommRing R] (y1 y2 : R) : R := y1 + y2

/-- Exact equivalence of the Brier-Joye unified slope with the chord slope `(y1 - y2)/(x1 - x2)`
    on any short-Weierstrass curve `y^2 = x^3 + a*x + b`, exact tangent specialization at `P1 = P2`,
    and exact symmetry `P1 ↔ P2` over any `CommRing R`. -/
theorem brier_joye_unified_slope {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    ((x1 - x2) * bjNum a x1 x2 = (y1 - y2) * bjDen y1 y2) ∧
    (bjNum a x1 x1 = 3 * x1 ^ 2 + a ∧ bjDen y1 y1 = 2 * y1) ∧
    (bjNum a x2 x1 = bjNum a x1 x2 ∧ bjDen y2 y1 = bjDen y1 y2) := by
  unfold bjNum bjDen
  refine ⟨?_, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  calc (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a)
      = (x1 ^ 3 + a * x1 + b) - (x2 ^ 3 + a * x2 + b) := by ring
    _ = y1 ^ 2 - y2 ^ 2 := by rw [← h1, ← h2]
    _ = (y1 - y2) * (y1 + y2) := by ring

/-- Exact cleared-denominator curve closure of the Brier-Joye unified sum point
    `(X3, Y3, D) = (N^2 - (x1 + x2)*D^2, N*(x1*D^2 - X3) - y1*D^3, D)` when `x1 = x2, y1 = y2`
    (verifying the unified formula directly yields a valid curve point on doubling). -/
theorem brier_joye_self_closure {R : Type*} [CommRing R] (a b x y : R)
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    let N := bjNum a x x
    let D := bjDen y y
    let X3 := N ^ 2 - (x + x) * D ^ 2
    let Y3 := N * (x * D ^ 2 - X3) - y * D ^ 3
    Y3 ^ 2 = X3 ^ 3 + a * X3 * D ^ 4 + b * D ^ 6 := by
  unfold bjNum bjDen
  dsimp only
  have hb : b = y ^ 2 - x ^ 3 - a * x := by
    have := congrArg (· - (x ^ 3 + a * x)) h
    calc b = (x ^ 3 + a * x + b) - (x ^ 3 + a * x) := by ring
      _ = y ^ 2 - (x ^ 3 + a * x) := this.symm
      _ = y ^ 2 - x ^ 3 - a * x := by ring
  rw [hb]
  ring

end B14C_1
