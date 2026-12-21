import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R150.3: Tripartite Pairing Power Symmetry
Over any commutative ring `M`, `((e P Q) ^ a) ^ b = (e P Q) ^ (a * b)`.
-/

theorem tripartite_pairing_power_sym {G M : Type*} [CommRing M]
    (e : G → G → M) (P Q : G) (a b : ℕ) :
    ((e P Q) ^ a) ^ b = (e P Q) ^ (a * b) := by
  rw [← pow_mul]
