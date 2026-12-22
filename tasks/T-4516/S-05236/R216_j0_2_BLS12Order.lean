import Mathlib.Tactic

namespace BLS12GroupOrder

def bls12_3p {R : Type*} [CommRing R] (x : R) : R :=
  (x - 1) ^ 2 * (x ^ 4 - x ^ 2 + 1) + 3 * x

def bls12_t {R : Type*} [CommRing R] (x : R) : R :=
  x + 1

def bls12_r {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 4 - x ^ 2 + 1

theorem bls12_cofactor_order {R : Type*} [CommRing R] (x : R) :
    bls12_3p x + 3 - 3 * bls12_t x = (x - 1) ^ 2 * bls12_r x := by
  unfold bls12_3p bls12_t bls12_r
  ring

end BLS12GroupOrder
