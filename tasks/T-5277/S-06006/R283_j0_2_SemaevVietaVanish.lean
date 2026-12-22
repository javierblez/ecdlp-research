import Mathlib.Tactic

namespace ECDLP.R283J0

/-- Vanishing of the j=0 3-variable Semaev summation polynomial `e2^2 - 4*e1*(e3 + b) = 0`
    from the collinear Vieta relations `e1 = m^2`, `e2 = -2*m*c`, `e3 = c^2 - b`. -/
theorem j0_semaev_f3_vieta_vanish {R : Type*} [CommRing R]
    (e1 e2 e3 m c b : R)
    (h1 : e1 = m ^ 2)
    (h2 : e2 = -2 * m * c)
    (h3 : e3 = c ^ 2 - b) :
    e2 ^ 2 - 4 * e1 * (e3 + b) = 0 := by
  rw [h1, h2, h3]
  ring

end ECDLP.R283J0
