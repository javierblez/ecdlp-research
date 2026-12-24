import Mathlib.Tactic

/-!
# T-8332 companion: birational map from Jacobi quartic to Weierstrass cubic

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R366`
proving `ECDLP.R366.H3`: for `S = 2(y + 1) + 2 a x^2` and
`y^2 = d x^4 + 2 a x^2 + 1`, the identity
`(2S)^2 = S^3 - 4 a x^2 S^2 + 4(a^2 - d) x^4 S` holds, establishing the
birational map `(x,y) |-> (S/x^2, 2S/x^3)` onto
`V^2 = U^3 - 4 a U^2 + 4(a^2 - d) U`.
-/

namespace ECDLP.R366

/-- Birational numerator `S = 2(y + 1) + 2 a x^2`. -/
def biratS {R : Type*} [CommRing R] (a x y : R) : R :=
  2 * (y + 1) + 2 * a * x ^ 2

/-- **T-8332 target theorem `ECDLP.R366.H3`**: exact Weierstrass cubic
identity for the Jacobi-quartic birational map. -/
theorem H3 {R : Type*} [CommRing R] (a d x y : R)
    (hcurve : y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1) :
    (2 * biratS a x y) ^ 2 =
      (biratS a x y) ^ 3 - 4 * a * x ^ 2 * (biratS a x y) ^ 2 +
        4 * (a ^ 2 - d) * x ^ 4 * biratS a x y := by
  dsimp only [biratS]
  linear_combination (-8 * (a * x ^ 2 + y + 1)) * hcurve

/-- Explicit Weierstrass coordinates `U = S / x^2`, `V = 2 S / x^3` satisfy
`V^2 = U^3 - 4 a U^2 + 4(a^2 - d) U` whenever `x != 0`. -/
theorem H3_weierstrass_coordinates {F : Type*} [Field F] (a d x y : F)
    (hcurve : y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1) (hx : x ≠ 0) :
    let S : F := biratS a x y
    let U : F := S / x ^ 2
    let V : F := 2 * S / x ^ 3
    V ^ 2 = U ^ 3 - 4 * a * U ^ 2 + 4 * (a ^ 2 - d) * U := by
  intro S U V
  have h := H3 a d x y hcurve
  have hS : (2 * S) ^ 2 =
      S ^ 3 - 4 * a * x ^ 2 * S ^ 2 + 4 * (a ^ 2 - d) * x ^ 4 * S := by
    dsimp only [S]
    exact h
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  dsimp only [U, V]
  field_simp [hx, hx2, hx3]
  linear_combination hS

end ECDLP.R366
