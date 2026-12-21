import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R135_j0.3: Exact Affine Chord-Addition Closure on y^2 = x^3 + b
Over any commutative ring `R`, if `(x1, y1)` and `(x2, y2)` lie on `y^2 = x^3 + b`
and `lam * (x2 - x1) = y2 - y1`, then `(x3, y3) = (lam^2 - x1 - x2, lam*(x1 - x3) - y1)`
satisfies `(x2 - x1) * (y3^2 - (x3^3 + b)) = 0`.
-/

theorem j0_chord_addition_closure {R : Type*} [CommRing R] (b x1 y1 x2 y2 lam : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (hch : lam * (x2 - x1) = y2 - y1) :
    (x2 - x1) * ((lam * (x1 - (lam ^ 2 - x1 - x2)) - y1) ^ 2 -
      ((lam ^ 2 - x1 - x2) ^ 3 + b)) = 0 := by
  calc (x2 - x1) * ((lam * (x1 - (lam ^ 2 - x1 - x2)) - y1) ^ 2 -
          ((lam ^ 2 - x1 - x2) ^ 3 + b))
      = (x2 - x1) * (y1 ^ 2 - (x1 ^ 3 + b)) +
        ((lam ^ 2 - x1 - x2) - x1) *
          (((y2 ^ 2 - (x2 ^ 3 + b)) - (y1 ^ 2 - (x1 ^ 3 + b))) +
            (lam * (x2 - x1) - (y2 - y1)) * (2 * y2 + (lam * (x2 - x1) - (y2 - y1)))) := by ring
    _ = (x2 - x1) * ((x1 ^ 3 + b) - (x1 ^ 3 + b)) +
        ((lam ^ 2 - x1 - x2) - x1) *
          ((((x2 ^ 3 + b) - (x2 ^ 3 + b)) - ((x1 ^ 3 + b) - (x1 ^ 3 + b))) +
            ((y2 - y1) - (y2 - y1)) * (2 * y2 + ((y2 - y1) - (y2 - y1)))) := by rw [h1, h2, hch]
    _ = 0 := by ring
