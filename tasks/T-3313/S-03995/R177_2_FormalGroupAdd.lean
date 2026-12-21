import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R177.2: Smart Attack Formal-Group Mod-p^2 Additivity & Quadratic Vanishing
Over any commutative ring `R`, `p*a1 + p*a2 = p*(a1 + a2)` and
`(p*a1)*(p*a2) = p^2 * (a1 * a2)`.
-/

theorem smart_formal_group_mod_p2 {R : Type*} [CommRing R] (p a1 a2 : R) :
    (p * a1 + p * a2 = p * (a1 + a2)) ∧
    ((p * a1) * (p * a2) = p ^ 2 * (a1 * a2)) := by
  constructor <;> ring
