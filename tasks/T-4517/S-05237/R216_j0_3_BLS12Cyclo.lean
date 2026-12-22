import Mathlib.Tactic

namespace BLS12Cyclotomic

theorem bls12_k12_divisibility {R : Type*} [CommRing R] (x : R) :
    x ^ 12 - 1 = (x ^ 4 - x ^ 2 + 1) * (x ^ 8 + x ^ 6 - x ^ 2 - 1) := by
  ring

end BLS12Cyclotomic
