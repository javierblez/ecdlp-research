import Mathlib.Tactic.Ring

namespace B14D_1

/-- `j = 0` (`a = 0`) Brier-Joye unified sum coordinates `(X3, Y3, Z3)` with `N = x1^2 + x1*x2 + x2^2`
    and `D = y1 + y2`. -/
def j0BjAdd {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R × R × R :=
  let N := x1 ^ 2 + x1 * x2 + x2 ^ 2
  let D := y1 + y2
  let X3 := N ^ 2 - (x1 + x2) * D ^ 2
  let Y3 := N * (x1 * D ^ 2 - X3) - y1 * D ^ 3
  (X3, Y3, D)

/-- Exact `j = 0` Brier-Joye slope identity `(x1 - x2)*(x1^2 + x1*x2 + x2^2) = (y1 - y2)*(y1 + y2)`
    and exact CM endomorphism `φ(x, y) = (w*x, y)` (`w^3 = 1`) equivariance
    `j0BjAdd (w*x1) y1 (w*x2) y2 = (w * X3, Y3, Z3)` over any `CommRing R`. -/
theorem j0_brier_joye_cm_equiv {R : Type*} [CommRing R] (b w x1 y1 x2 y2 : R)
    (hw : w ^ 3 = 1)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    ((x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2) = (y1 - y2) * (y1 + y2)) ∧
    let res := j0BjAdd x1 y1 x2 y2
    j0BjAdd (w * x1) y1 (w * x2) y2 = (w * res.1, res.2.1, res.2.2) := by
  have hw4 : w ^ 4 = w := by calc w ^ 4 = w ^ 3 * w := by ring
    _ = 1 * w := by rw [hw]
    _ = w := by ring
  have hw6 : w ^ 6 = 1 := by calc w ^ 6 = (w ^ 3) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hw]
    _ = 1 := by ring
  constructor
  · calc (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2) = (x1 ^ 3 + b) - (x2 ^ 3 + b) := by ring
      _ = y1 ^ 2 - y2 ^ 2 := by rw [← h1, ← h2]
      _ = (y1 - y2) * (y1 + y2) := by ring
  · unfold j0BjAdd
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · calc ((w * x1) ^ 2 + w * x1 * (w * x2) + (w * x2) ^ 2) ^ 2 -
            (w * x1 + w * x2) * (y1 + y2) ^ 2
          = w ^ 4 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) ^ 2 - w * (x1 + x2) * (y1 + y2) ^ 2 := by ring
        _ = w * (x1 ^ 2 + x1 * x2 + x2 ^ 2) ^ 2 - w * (x1 + x2) * (y1 + y2) ^ 2 := by rw [hw4]
        _ = w * ((x1 ^ 2 + x1 * x2 + x2 ^ 2) ^ 2 - (x1 + x2) * (y1 + y2) ^ 2) := by ring
    · calc ((w * x1) ^ 2 + w * x1 * (w * x2) + (w * x2) ^ 2) *
            (w * x1 * (y1 + y2) ^ 2 -
              (((w * x1) ^ 2 + w * x1 * (w * x2) + (w * x2) ^ 2) ^ 2 -
                (w * x1 + w * x2) * (y1 + y2) ^ 2)) - y1 * (y1 + y2) ^ 3
          = w ^ 3 * ((x1 ^ 2 + x1 * x2 + x2 ^ 2) * (x1 * (y1 + y2) ^ 2 + (x1 + x2) * (y1 + y2) ^ 2)) -
            w ^ 6 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) ^ 3 - y1 * (y1 + y2) ^ 3 := by ring
        _ = 1 * ((x1 ^ 2 + x1 * x2 + x2 ^ 2) * (x1 * (y1 + y2) ^ 2 + (x1 + x2) * (y1 + y2) ^ 2)) -
            1 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) ^ 3 - y1 * (y1 + y2) ^ 3 := by rw [hw, hw6]
        _ = (x1 ^ 2 + x1 * x2 + x2 ^ 2) *
            (x1 * (y1 + y2) ^ 2 - ((x1 ^ 2 + x1 * x2 + x2 ^ 2) ^ 2 - (x1 + x2) * (y1 + y2) ^ 2)) -
            y1 * (y1 + y2) ^ 3 := by ring

end B14D_1
