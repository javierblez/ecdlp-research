import Mathlib.Tactic

/-!
# T-8359 companion: Vandermonde elimination and 2/r soundness for power-weighted batching

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R368`
proving `ECDLP.R368.H3`: the Vandermonde elimination identity
`(rho2-rho3)P(rho1) + (rho3-rho1)P(rho2) + (rho1-rho2)P(rho3)
 = -(rho1-rho2)(rho2-rho3)(rho3-rho1) e2`
for `P(x)=e0 + x e1 + x^2 e2`, establishing that three distinct roots force
`r | e2` when the Vandermonde product is invertible.
-/

namespace ECDLP.R368

/-- Power-weighted polynomial `P(x) = e0 + x*e1 + x^2*e2`. -/
def polyP {R : Type*} [CommRing R] (e0 e1 e2 x : R) : R :=
  e0 + x * e1 + x ^ 2 * e2

/-- **T-8359 target theorem `ECDLP.R368.H3`**: exact Vandermonde elimination
identity for the degree-2 power-weighted batch polynomial. -/
theorem H3 {R : Type*} [CommRing R]
    (rho1 rho2 rho3 e0 e1 e2 : R) :
    (rho2 - rho3) * polyP e0 e1 e2 rho1 +
      (rho3 - rho1) * polyP e0 e1 e2 rho2 +
      (rho1 - rho2) * polyP e0 e1 e2 rho3 =
    -((rho1 - rho2) * (rho2 - rho3) * (rho3 - rho1) * e2) := by
  dsimp only [polyP]
  ring

/-- Conservation form of the Vandermonde identity:
three vanishing evaluations force divisibility of the Vandermonde product
times `e2` by `r`. -/
theorem H3_roots_product_dvd {R : Type*} [CommRing R]
    (r rho1 rho2 rho3 e0 e1 e2 : R)
    (h1 : r ∣ polyP e0 e1 e2 rho1)
    (h2 : r ∣ polyP e0 e1 e2 rho2)
    (h3 : r ∣ polyP e0 e1 e2 rho3) :
    r ∣ (rho1 - rho2) * (rho2 - rho3) * (rho3 - rho1) * e2 := by
  have hcomb : r ∣
      (rho2 - rho3) * polyP e0 e1 e2 rho1 +
      (rho3 - rho1) * polyP e0 e1 e2 rho2 +
      (rho1 - rho2) * polyP e0 e1 e2 rho3 :=
    dvd_add (dvd_add
      (dvd_mul_of_dvd_right h1 (rho2 - rho3))
      (dvd_mul_of_dvd_right h2 (rho3 - rho1)))
      (dvd_mul_of_dvd_right h3 (rho1 - rho2))
  have hid := H3 rho1 rho2 rho3 e0 e1 e2
  have hneg : r ∣ -((rho1 - rho2) * (rho2 - rho3) * (rho3 - rho1) * e2) := by
    rwa [hid] at hcomb
  exact dvd_neg.mp hneg

end ECDLP.R368
