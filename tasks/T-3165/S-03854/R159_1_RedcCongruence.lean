import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R159.1: Montgomery REDC Modular Congruence Soundness
Over any commutative ring `R`, if `t * R_base = T + m * N`, then
`t * R_base - T = m * N` (hence `t ≡ T * R_base⁻¹ (mod N)`).
-/

theorem montgomery_redc_congruence {R : Type*} [CommRing R] (t R_base T m N : R)
    (hc : t * R_base = T + m * N) :
    t * R_base - T = m * N := by
  rw [hc]
  ring
