import Mathlib.Tactic

namespace BirationalMontEdPoly

theorem birational_mont_ed_poly {R : Type*} [CommRing R] (A x y : R) :
    (1 + y) ^ 2 + A * (1 + y) * (1 - y) + (1 - y) ^ 2 =
    (A + 2) - (A - 2) * y ^ 2 := by
  have _ := x
  ring

end BirationalMontEdPoly
