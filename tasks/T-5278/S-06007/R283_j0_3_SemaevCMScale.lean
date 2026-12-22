import Mathlib.Tactic

namespace ECDLP.R283J0

/-- CM `[omega]` weight-1 homogeneity of the j=0 Semaev polynomial `f_3` under `omega^3 = 1`:
    `(omega^2 * e2)^2 - 4*(omega * e1)*(e3 + b) = omega * (e2^2 - 4*e1*(e3 + b))`. -/
theorem j0_semaev_f3_cm_scale {R : Type*} [CommRing R]
    (e1 e2 e3 b omega : R)
    (hw3 : omega ^ 3 = 1) :
    (omega ^ 2 * e2) ^ 2 - 4 * (omega * e1) * (e3 + b) =
      omega * (e2 ^ 2 - 4 * e1 * (e3 + b)) := by
  linear_combination omega * e2 ^ 2 * hw3

end ECDLP.R283J0
