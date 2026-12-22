import Mathlib.Tactic

namespace ECDLP.R248J0

/-- Projective CM `[omega]` equivariance of RCB j=0 doubling:
    under `X |-> omega * X`, `X3` scales by `omega` while `Y3` and `Z3` are invariant. -/
theorem rcb_j0_cm_equivariance {R : Type*} [CommRing R]
    (X Y Z b omega : R) :
    2 * (omega * X) * Y * (Y ^ 2 - 9 * b * Z ^ 2) =
      omega * (2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2)) := by
  ring

end ECDLP.R248J0
