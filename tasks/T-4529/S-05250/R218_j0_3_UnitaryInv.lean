import Mathlib.Tactic

namespace Fp12UnitaryInv

theorem unitary_conjugate_inv {R : Type*} [CommRing R] (v a b : R)
    (h : a ^ 2 - v * b ^ 2 = 1) :
    a * a - v * b * b = 1 ∧ a * (-b) + b * a = 0 := by
  constructor
  · linear_combination h
  · ring

end Fp12UnitaryInv
