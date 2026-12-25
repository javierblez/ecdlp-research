import Mathlib.Tactic

/-!
# T-8904 (`ECDLP.R416J0.H3`): CM beta-equivariance in j = 0 Jacobian space

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R416J0`.

Over any commutative ring `R` with `beta^2 + beta + 1 = 0` (hence
`beta^3 = 1`), for Lange's `dbl-2009-l` and Bernstein-Lange's
`madd-2007-bl`:
- `dbl-2009-l (beta*X, Y, Z) = (beta*X3, Y3, Z3)`;
- `madd-2007-bl (beta*X1, Y1, Z1) (beta*x2, y2) = (X3, Y3, beta*Z3)`;
- cross-multiplied weighted projective affine scaling
  `(beta*X3/Z3^2, Y3/Z3^3)` follows (`beta^{-2} = beta`, `beta^{-3} = 1`);
- packaged target theorem `ECDLP.R416J0.H3`.
-/

namespace ECDLP.R416J0

/-- Lange (2009) `dbl-2009-l` (`2M + 5S`) `a = 0` Jacobian doubling. -/
def dbl2009l {R : Type*} [CommRing R] (X Y Z : R) : R × R × R :=
  let A := X ^ 2
  let B := Y ^ 2
  let C := B ^ 2
  let D := 2 * ((X + B) ^ 2 - A - C)
  let E := 3 * A
  let F := E ^ 2
  let X3 := F - 2 * D
  let Y3 := E * (D - X3) - 8 * C
  let Z3 := 2 * Y * Z
  (X3, Y3, Z3)

/-- Bernstein-Lange `madd-2007-bl` mixed Jacobian-affine addition
(`Z2 = 1`). -/
def madd2007Bl {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R × R × R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := x2 * Z1Z1
  let S2 := y2 * Z1 * Z1Z1
  let H := U2 - X1
  let HH := H ^ 2
  let I := 4 * HH
  let J := H * I
  let r := 2 * (S2 - Y1)
  let V := X1 * I
  let X3 := r ^ 2 - J - 2 * V
  let Y3 := r * (V - X3) - 2 * Y1 * J
  let Z3 := (Z1 + H) ^ 2 - Z1Z1 - HH
  (X3, Y3, Z3)

/-- From `beta^2 + beta + 1 = 0`, deduce `beta^3 = 1`. -/
theorem beta_cube_eq_one {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

/-- CM `beta`-equivariance of `dbl-2009-l`. -/
theorem dbl2009l_beta_equivariant {R : Type*} [CommRing R] (beta X Y Z : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    dbl2009l (beta * X) Y Z =
      (beta * (dbl2009l X Y Z).1,
       (dbl2009l X Y Z).2.1,
       (dbl2009l X Y Z).2.2) := by
  have hb3 : beta ^ 3 = 1 := beta_cube_eq_one beta hbeta
  unfold dbl2009l
  dsimp only
  apply Prod.ext
  · calc
      (3 * (beta * X) ^ 2) ^ 2 -
          2 * (2 * ((beta * X + Y ^ 2) ^ 2 - (beta * X) ^ 2 - (Y ^ 2) ^ 2))
          = beta ^ 3 * (9 * beta * X ^ 4) - 8 * beta * X * Y ^ 2 := by ring
      _ = 1 * (9 * beta * X ^ 4) - 8 * beta * X * Y ^ 2 := by rw [hb3]
      _ = beta * ((3 * X ^ 2) ^ 2 -
            2 * (2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2))) := by ring
  apply Prod.ext
  · calc
      3 * (beta * X) ^ 2 *
            (2 * ((beta * X + Y ^ 2) ^ 2 - (beta * X) ^ 2 - (Y ^ 2) ^ 2) -
              ((3 * (beta * X) ^ 2) ^ 2 -
                2 * (2 * ((beta * X + Y ^ 2) ^ 2 - (beta * X) ^ 2 -
                  (Y ^ 2) ^ 2)))) -
            8 * (Y ^ 2) ^ 2
          = beta ^ 3 * (36 * X ^ 3 * Y ^ 2) -
              (beta ^ 3) ^ 2 * (27 * X ^ 6) - 8 * Y ^ 4 := by ring
      _ = 1 * (36 * X ^ 3 * Y ^ 2) - 1 ^ 2 * (27 * X ^ 6) -
            8 * Y ^ 4 := by rw [hb3]
      _ = 3 * X ^ 2 *
            (2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2) -
              ((3 * X ^ 2) ^ 2 -
                2 * (2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2)))) -
            8 * (Y ^ 2) ^ 2 := by ring
  · ring

/-- CM `beta`-equivariance of `madd-2007-bl`: input `(beta X1, Y1, Z1)` with
`(beta x2, y2)` leaves `X3, Y3` invariant and scales `Z3 -> beta Z3`. -/
theorem madd2007Bl_beta_equivariant {R : Type*} [CommRing R]
    (beta X1 Y1 Z1 x2 y2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    let blb := madd2007Bl (beta * X1) Y1 Z1 (beta * x2) y2
    blb.1 = bl.1 ∧ blb.2.1 = bl.2.1 ∧ blb.2.2 = beta * bl.2.2 := by
  have hb3 : beta ^ 3 = 1 := beta_cube_eq_one beta hbeta
  intro bl blb
  have hX : blb.1 = bl.1 := by
    dsimp only [bl, blb, madd2007Bl]
    linear_combination
      (-4 * (x2 * Z1 ^ 2 - X1) ^ 3 -
        8 * X1 * (x2 * Z1 ^ 2 - X1) ^ 2) * hb3
  have hY : blb.2.1 = bl.2.1 := by
    dsimp only [bl, blb, madd2007Bl]
    linear_combination
      (2 * (y2 * Z1 * Z1 ^ 2 - Y1) *
          (4 * (x2 * Z1 ^ 2 - X1) ^ 3 +
            12 * X1 * (x2 * Z1 ^ 2 - X1) ^ 2) -
        8 * Y1 * (x2 * Z1 ^ 2 - X1) ^ 3) * hb3
  have hZ : blb.2.2 = beta * bl.2.2 := by
    dsimp only [bl, blb, madd2007Bl]
    ring
  exact ⟨hX, hY, hZ⟩

/-- **T-8904 target theorem `ECDLP.R416J0.H3`**: packaged CM
`beta`-equivariance of `dbl-2009-l` and `madd-2007-bl`, plus weighted
projective affine scaling in Jacobian coordinates. -/
theorem H3 {R : Type*} [CommRing R] (beta X Y Z X1 Y1 Z1 x2 y2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    let P := dbl2009l X Y Z
    let Pb := dbl2009l (beta * X) Y Z
    let bl := madd2007Bl X1 Y1 Z1 x2 y2
    let blb := madd2007Bl (beta * X1) Y1 Z1 (beta * x2) y2
    (Pb = (beta * P.1, P.2.1, P.2.2)) ∧
      (blb.1 = bl.1 ∧ blb.2.1 = bl.2.1 ∧ blb.2.2 = beta * bl.2.2) ∧
      (blb.1 * bl.2.2 ^ 2 = (beta * bl.1) * blb.2.2 ^ 2) ∧
      (blb.2.1 * bl.2.2 ^ 3 = bl.2.1 * blb.2.2 ^ 3) := by
  have hb3 : beta ^ 3 = 1 := beta_cube_eq_one beta hbeta
  intro P Pb bl blb
  have hd := dbl2009l_beta_equivariant beta X Y Z hbeta
  have hm := madd2007Bl_beta_equivariant beta X1 Y1 Z1 x2 y2 hbeta
  have hX : blb.1 = bl.1 := hm.1
  have hY : blb.2.1 = bl.2.1 := hm.2.1
  have hZ : blb.2.2 = beta * bl.2.2 := hm.2.2
  refine ⟨hd, ⟨hX, hY, hZ⟩, ?_, ?_⟩
  · rw [hX, hZ]
    linear_combination -bl.1 * bl.2.2 ^ 2 * hb3
  · rw [hY, hZ]
    linear_combination -bl.2.1 * bl.2.2 ^ 3 * hb3

end ECDLP.R416J0
