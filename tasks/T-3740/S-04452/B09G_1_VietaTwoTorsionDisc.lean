import Mathlib.Tactic.Ring

namespace B09G_1

/-- Exact Vieta 2-torsion cubic discriminant theorem over any `CommRing R`: when the three
    2-torsion `x`-coordinates `e1, e2, e3` satisfy `e1 + e2 + e3 = 0`, `a = e1*e2 + e2*e3 + e3*e1`,
    and `b = -e1*e2*e3`, the curve polynomial splits as `(x - e1)*(x - e2)*(x - e3)` and the
    Weierstrass discriminant `-16*(4*a^3 + 27*b^2)` equals `16 * ((e1 - e2)*(e2 - e3)*(e3 - e1))^2`. -/
theorem sw_vieta_discriminant {R : Type*} [CommRing R] (e1 e2 e3 x : R)
    (hsum : e1 + e2 + e3 = 0) :
    let a := e1 * e2 + e2 * e3 + e3 * e1
    let b := -(e1 * e2 * e3)
    (x - e1) * (x - e2) * (x - e3) = x ^ 3 + a * x + b ∧
    16 * ((e1 - e2) * (e2 - e3) * (e3 - e1)) ^ 2 = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  have he3 : e3 = -(e1 + e2) := by
    have := congrArg (· - (e1 + e2)) hsum
    calc e3 = (e1 + e2 + e3) - (e1 + e2) := by ring
      _ = 0 - (e1 + e2) := this
      _ = -(e1 + e2) := by ring
  dsimp only
  rw [he3]
  exact ⟨by ring, by ring⟩

/-- Chord-law cubic Vieta expansion: for any `x1, x2, λ, ν`, setting `x3 = λ^2 - x1 - x2` yields
    the exact cubic remainder identity `(x - x1)*(x - x2)*(x - x3) = x^3 - λ^2*x^2 + ...`. -/
theorem sw_chord_vieta_sum {R : Type*} [CommRing R] (x1 x2 lam : R) :
    let x3 := lam ^ 2 - x1 - x2
    x1 + x2 + x3 = lam ^ 2 ∧
    (∀ x : R, (x - x1) * (x - x2) * (x - x3) =
      x ^ 3 - lam ^ 2 * x ^ 2 + (x1 * x2 + x2 * x3 + x3 * x1) * x - x1 * x2 * x3) := by
  dsimp only
  exact ⟨by ring, fun _ => by ring⟩

end B09G_1
