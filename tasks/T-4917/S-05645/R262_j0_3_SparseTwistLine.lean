import Mathlib.Tactic

namespace ECDLP.R262J0

/-- Sextic-twist sparse Miller line expansion in `F_{p^12} = F_{p^2}[w]/(w^6 - xi)`:
    evaluating the lifted chord line `L_{psi(T'), psi(Q')}(xP, yP)` populates only the
    3 sparse slots `w^2`, `w^3`, and `w^5` (saving 50% of `F_{p^12}` multiplications). -/
theorem miller_sparse_twist_line {R : Type*} [CommRing R]
    (xT' yT' xQ' yQ' xP yP w : R) :
    (xQ' * w ^ 2 - xT' * w ^ 2) * (yP - yT' * w ^ 3) -
      (yQ' * w ^ 3 - yT' * w ^ 3) * (xP - xT' * w ^ 2) =
    ((xQ' - xT') * yP) * w ^ 2 -
    ((yQ' - yT') * xP) * w ^ 3 +
    ((yQ' - yT') * xT' - (xQ' - xT') * yT') * w ^ 5 := by
  ring

end ECDLP.R262J0
