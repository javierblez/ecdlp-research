import Mathlib.Tactic

namespace BNGroupOrder

def bn_p {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

def bn_t {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 1

def bn_r {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

theorem bn_group_order {R : Type*} [CommRing R] (u : R) :
    bn_p u + 1 - bn_t u = bn_r u := by
  unfold bn_p bn_t bn_r
  ring

end BNGroupOrder
