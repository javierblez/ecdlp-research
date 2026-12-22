import Mathlib.Tactic

namespace ECDLP.R322J0

/-- Exact universal `j=0` 3-isogeny `phi : E_b -> E_{-27*b}` curve-closure identity `(x^3+b)*(x^3-8*b)^2 = (x^3+4*b)^3 - 27*b*x^6`. -/
theorem j0_velu3_curve_closure {R : Type*} [CommRing R] (x b : R) :
    (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
  ring

end ECDLP.R322J0
