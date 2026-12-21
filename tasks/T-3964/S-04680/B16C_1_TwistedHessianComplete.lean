import Mathlib.Tactic.Ring

namespace B16C_1

def thPoly {R : Type*} [CommRing R] (a d X Y Z : R) : R :=
  a * X ^ 3 + Y ^ 3 + Z ^ 3 - d * X * Y * Z

/-- BCKL (2015) rotated complete addition on Twisted Hessian `a*X^3 + Y^3 + Z^3 = d*X*Y*Z`. -/
def thRotAdd {R : Type*} [CommRing R] (a X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  (X1 * Z1 * Z2 ^ 2 - X2 * Y1 ^ 2 * Y2,
   Y1 * Z1 * Y2 ^ 2 - a * X1 ^ 2 * X2 * Z2,
   a * X1 * X2 ^ 2 * Y1 - Y2 * Z1 ^ 2 * Z2)

/-- BCKL (2015) `d`-free doubling formula on Twisted Hessian curves. -/
def thDbl {R : Type*} [CommRing R] (a X Y Z : R) : R × R × R :=
  (X * (Z ^ 3 - Y ^ 3), Z * (Y ^ 3 - a * X ^ 3), Y * (a * X ^ 3 - Z ^ 3))

/-- Exact universal polynomial closure identity for Twisted Hessian rotated complete addition
    over ANY `CommRing R`: `E(P3) = (3*a*X1*Y1*Z1*(X2*Y2*Z2)^2 - K1)*E(P1) + (K2 - 3*a*(X1*Y1*Z1)^2*X2*Y2*Z2)*E(P2)`. -/
theorem twisted_hessian_rot_add_preserves_curve {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : thPoly a d X1 Y1 Z1 = 0) (h2 : thPoly a d X2 Y2 Z2 = 0) :
    let P3 := thRotAdd a X1 Y1 Z1 X2 Y2 Z2
    thPoly a d P3.1 P3.2.1 P3.2.2 = 0 := by
  dsimp only
  let K1 := Z1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 + a ^ 2 * X1 ^ 3 * X2 ^ 3 * Z2 ^ 3 + a * Y1 ^ 3 * X2 ^ 3 * Y2 ^ 3
  let K2 := a * X1 ^ 3 * Z1 ^ 3 * Z2 ^ 3 + Y1 ^ 3 * Z1 ^ 3 * Y2 ^ 3 + a ^ 2 * X1 ^ 3 * Y1 ^ 3 * X2 ^ 3
  have hid :
      thPoly a d (thRotAdd a X1 Y1 Z1 X2 Y2 Z2).1 (thRotAdd a X1 Y1 Z1 X2 Y2 Z2).2.1
          (thRotAdd a X1 Y1 Z1 X2 Y2 Z2).2.2 =
      (3 * a * X1 * Y1 * Z1 * (X2 * Y2 * Z2) ^ 2 - K1) * thPoly a d X1 Y1 Z1 +
      (K2 - 3 * a * (X1 * Y1 * Z1) ^ 2 * X2 * Y2 * Z2) * thPoly a d X2 Y2 Z2 := by
    unfold thPoly thRotAdd
    dsimp only [K1, K2]
    ring
  rw [hid, h1, h2]
  ring

/-- Doubling specialization, identity laws at `O = (0, 1, -1)`, and negation `-(X, Y, Z) = (X, Z, Y)`
    for Twisted Hessian rotated complete addition. -/
theorem twisted_hessian_dbl_id_neg {R : Type*} [CommRing R] (a d X Y Z : R) :
    (thRotAdd a X Y Z X Y Z = thDbl a X Y Z) ∧
    (thRotAdd a 0 1 (-1) X Y Z = (-Y * X, -Y * Y, -Y * Z)) ∧
    (thRotAdd a X Y Z 0 1 (-1) = (Z * X, Z * Y, Z * Z)) ∧
    (thPoly a d X Z Y = thPoly a d X Y Z) := by
  unfold thRotAdd thDbl thPoly
  refine ⟨?_, ?_, ?_, by ring⟩
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B16C_1
