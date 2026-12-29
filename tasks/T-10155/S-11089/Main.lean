import Mathlib.Tactic

namespace ECDLP.T10155

variable {R : Type*} [CommRing R]

/-- Symmetrized S3 Semaev polynomial Stilde_3(e1, e2, x3) = x3^2 - e1 * x3 + e2. -/
def Stilde3 (e1 e2 x3 : R) : R :=
  x3^2 - e1 * x3 + e2

/-- Stilde3 identity expansion. -/
theorem stilde3_identity (e1 e2 x3 : R) :
    Stilde3 e1 e2 x3 = x3^2 - e1 * x3 + e2 := by
  rfl

end ECDLP.T10155
