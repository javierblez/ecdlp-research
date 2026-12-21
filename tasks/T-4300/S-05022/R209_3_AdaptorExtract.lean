import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Defs

namespace R209_3

/-- Exact atomic-swap witness extraction from an adapted Schnorr signature:
    s = s_hat + t -> t = s - s_hat. -/
theorem adaptor_witness_extract (s s_hat t : ℤ) (hs : s = s_hat + t) :
    t = s - s_hat := by
  rw [hs]
  ring

/-- Group commitment consequence: if T = t•G0 and s = s_hat + t, then (s - s_hat)•G0 = T. -/
theorem adaptor_witness_commit {G : Type*} [AddCommGroup G] (G0 T : G) (s s_hat t : ℤ)
    (hT : T = t • G0) (hs : s = s_hat + t) :
    (s - s_hat) • G0 = T := by
  rw [← adaptor_witness_extract s s_hat t hs, hT]

end R209_3
