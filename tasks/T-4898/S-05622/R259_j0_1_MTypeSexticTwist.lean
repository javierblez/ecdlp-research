import Mathlib.Tactic

namespace ECDLP.R259J0

/-- M-type sextic-twist embedding `E'(F_{p^2}) -> E(F_{p^12})` for j=0 pairing curves:
    given `w^6 = xi`, `xi * b_tw = b`, and `y'^2 = x'^3 + b_tw`,
    the twist map `(x', y') |-> (x' * w^2, y' * w^3)` lands on `Y^2 = X^3 + b`. -/
theorem sextic_twist_mtype_embed {R : Type*} [CommRing R]
    (x' y' b b_tw xi w : R)
    (hw6 : w ^ 6 = xi)
    (hbtw : xi * b_tw = b)
    (hE' : y' ^ 2 = x' ^ 3 + b_tw) :
    (y' * w ^ 3) ^ 2 = (x' * w ^ 2) ^ 3 + b := by
  linear_combination w ^ 6 * hE' + b_tw * hw6 + hbtw

end ECDLP.R259J0
