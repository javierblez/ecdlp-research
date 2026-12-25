import Mathlib.Tactic

/-!
# T-8998 (`ECDLP.R387.H1`): general Velu 3-isogeny cleared-denominator curve preservation

Standalone Lean 4 + Mathlib formalization over any commutative ring,
proving `ECDLP.R387.H1`.
-/

namespace ECDLP.R387

/-- Short Weierstrass 3-division polynomial `psi_3(x)` for
`y^2 = x^3 + a*x + b`. -/
def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- `ECDLP.R387.H1`: for `E : y^2 = x^3 + a*x + b` and a 3-torsion point
`(r, s)` (`s^2 = r^3 + a*r + b`, `psi3 a b r = 0`), the Velu 3-isogeny
`Xn = x*d^2 + v*d + u`, `Yn = y*(d^3 - v*d - 2*u)` with `d=x-r`,
`v=2*(3*r^2+a)`, `u=4*s^2` satisfies the cleared-denominator conservation
`Yn^2 = Xn^3 + a'*Xn*d^4 + b'*d^6` over any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] :
    ∀ (a b r s x y : R),
      s ^ 2 = r ^ 3 + a * r + b →
      psi3 a b r = 0 →
      y ^ 2 = x ^ 3 + a * x + b →
      let d : R := x - r
      let v : R := 2 * (3 * r ^ 2 + a)
      let u : R := 4 * s ^ 2
      let Xn : R := x * d ^ 2 + v * d + u
      let Yn : R := y * (d ^ 3 - v * d - 2 * u)
      let ap : R := a - 10 * (3 * r ^ 2 + a)
      let bp : R := b - 14 * (2 * s ^ 2 + r * (3 * r ^ 2 + a))
      Yn ^ 2 = Xn ^ 3 + ap * Xn * d ^ 4 + bp * d ^ 6 := by
  intro a b r s x y hs hpsi hy d v u Xn Yn ap bp
  unfold psi3 at hpsi
  grind

end ECDLP.R387
