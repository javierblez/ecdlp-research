import Mathlib.Tactic

namespace BLS12CMNorm

def bls12_3p {R : Type*} [CommRing R] (x : R) : R :=
  (x - 1) ^ 2 * (x ^ 4 - x ^ 2 + 1) + 3 * x

def bls12_t {R : Type*} [CommRing R] (x : R) : R :=
  x + 1

theorem bls12_cm_norm_eq {R : Type*} [CommRing R] (x : R) :
    4 * bls12_3p x - 3 * (bls12_t x) ^ 2 = ((x - 1) * (2 * x ^ 2 - 1)) ^ 2 := by
  unfold bls12_3p bls12_t
  ring

end BLS12CMNorm
