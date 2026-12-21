import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R174_j0.1: BLS12 Embedding-Degree-12 Cyclotomic Identity `Phi_12(t - 1) = r(x)`
Proves over any `CommRing R` that `(blsT x - 1)^4 - (blsT x - 1)^2 + 1 = blsR x`.
-/

def blsR {R : Type*} [CommRing R] (x : R) : R := x ^ 4 - x ^ 2 + 1
def blsT {R : Type*} [CommRing R] (x : R) : R := x + 1

theorem bls12_phi12_id {R : Type*} [CommRing R] (x : R) :
    (blsT x - 1) ^ 4 - (blsT x - 1) ^ 2 + 1 = blsR x := by
  unfold blsT blsR; ring
