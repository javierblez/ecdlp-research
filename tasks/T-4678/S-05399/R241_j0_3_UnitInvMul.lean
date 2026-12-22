import Mathlib.Tactic

namespace MontUnitInvMul

theorem unit_inv_mul_closure {R : Type*} [CommRing R]
    (a b ainv binv : R) (ha : ainv * a = 1) (hb : binv * b = 1) :
    (ainv * binv) * (a * b) = 1 := by
  calc
    (ainv * binv) * (a * b) = (ainv * a) * (binv * b) := by ring
    _ = 1 * 1 := by rw [ha, hb]
    _ = 1 := by ring

end MontUnitInvMul
