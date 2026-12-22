import Mathlib.Tactic

namespace BNTwistOrder

def bn_p {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

def bn_t {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 1

theorem bn_twist_order {R : Type*} [CommRing R] (u : R) :
    bn_p u + 1 + bn_t u = 36 * u ^ 4 + 36 * u ^ 3 + 30 * u ^ 2 + 6 * u + 3 := by
  unfold bn_p bn_t
  ring

end BNTwistOrder
