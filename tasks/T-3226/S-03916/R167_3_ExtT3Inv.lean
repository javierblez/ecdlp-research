import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R167.3: HWCD Extended Twisted Edwards Output T3-Invariant
Over any commutative ring `R`, `(E * F) * (G * H) = (F * G) * (E * H)`.
-/

theorem hwcd_output_t3_invariant {R : Type*} [CommRing R] (E F G H : R) :
    (E * F) * (G * H) = (F * G) * (E * H) := by
  ring
