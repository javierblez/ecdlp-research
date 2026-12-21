import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace B06G_2

/-- Pollard's Kangaroo collision extraction: if tame kangaroo `(b + dT)•P` collides with
    wild kangaroo `Q + dW•P`, then `Q = (b + dT - dW)•P`. -/
theorem kangaroo_collision_extract {G : Type*} [AddCommGroup G]
    (P Q : G) (b dT dW : ℤ)
    (hcol : (b + dT) • P = Q + dW • P) :
    Q = (b + dT - dW) • P := by
  rw [sub_zsmul]
  have hsub := congrArg (· - dW • P) hcol
  have hr : Q + dW • P - dW • P = Q := by abel
  have hl : (b + dT) • P - dW • P = (b + dT) • P + -(dW • P) := by abel
  rw [hl, hr] at hsub
  exact hsub.symm

/-- Interval overshoot termination bound: for any secret `x ∈ [a, b]`, if the wild kangaroo
    travels `dW > (b - a) + dT`, then its total scalar `x + dW` strictly exceeds the tame
    trap position `b + dT`. -/
theorem kangaroo_overshoot_bound (a b x dT dW : ℤ)
    (hlo : a ≤ x) (hW : (b - a) + dT < dW) :
    b + dT < x + dW := by
  linarith

/-- Post-collision deterministic synchronization: once wild position `Q + dW•P` equals
    tame position `(b + dT)•P`, applying any subsequent jump sum `S` preserves exact equality
    `(Q + (dW + S)•P) = (b + dT + S)•P`. -/
theorem kangaroo_post_collision_sync {G : Type*} [AddCommGroup G]
    (P Q : G) (b dT dW S : ℤ)
    (hcol : Q + dW • P = (b + dT) • P) :
    Q + (dW + S) • P = (b + dT + S) • P := by
  rw [add_zsmul, add_zsmul]
  calc
    Q + (dW • P + S • P) = (Q + dW • P) + S • P := by abel
    _ = (b + dT) • P + S • P := by rw [hcol]

end B06G_2
