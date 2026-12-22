import Mathlib.Tactic

namespace J0PastaTwistSum

theorem pasta_twist_order_sum {R : Type*} [CommRing R] (p t : R) :
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) := by
  ring

end J0PastaTwistSum
