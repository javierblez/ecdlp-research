import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Twisted Fermat-Hessian Model for `j = 0` Elliptic Curves (`T-7878` / `R905`)

Formalizes the birational equivalence between the twisted Fermat-Hessian cubic
`U^3 + V^3 + a * W^3 = 0` and the projective short Weierstrass `j = 0` curve
`Y^2 * Z = X^3 - 432 * a^2 * Z^3`, together with Joye-Quisquater doubling,
negation-swap compatibility, CM `ω`-action preservation and equivariance,
and exact projective agreement with short-Weierstrass elliptic-curve doubling.
-/

namespace ECDLP.R905J0

section GeneralRing

variable {R : Type*} [CommRing R]

/-- Projective point triple `(U, V, W)` on the twisted Fermat-Hessian cubic. -/
def onTwistedHessian (a U V W : R) : Prop :=
  U ^ 3 + V ^ 3 + a * W ^ 3 = 0

/-- Projective point triple `(X, Y, Z)` on the short Weierstrass curve
`Y^2 * Z = X^3 - 432 * a^2 * Z^3`. -/
def onWeierstrass (a X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 - 432 * a ^ 2 * Z ^ 3

/-- Forward birational map from twisted Fermat-Hessian to projective Weierstrass:
`(U, V, W) ↦ (-12 * a * W, 36 * a * (U - V), U + V)`. -/
def toWeierstrass (a U V W : R) : R × R × R :=
  (-12 * a * W, 36 * a * (U - V), U + V)

/-- Inverse birational map from projective Weierstrass to twisted Fermat-Hessian:
`(X, Y, Z) ↦ (36 * a * Z + Y, 36 * a * Z - Y, -6 * X)`. -/
def fromWeierstrass (a X Y Z : R) : R × R × R :=
  (36 * a * Z + Y, 36 * a * Z - Y, -6 * X)

/-- Negation involution on the twisted Fermat-Hessian cubic: `(U, V, W) ↦ (V, U, W)`. -/
def negPt (U V W : R) : R × R × R :=
  (V, U, W)

/-- Complex-multiplication action `ω` on the twisted Fermat-Hessian cubic:
`(U, V, W) ↦ (U, V, ω * W)`. -/
def cmPt (ω U V W : R) : R × R × R :=
  (U, V, ω * W)

/-- Joye-Quisquater doubling formula on the twisted Fermat-Hessian cubic:
`(U₃, V₃, W₃) = (V * (a * W^3 - U^3), U * (V^3 - a * W^3), W * (U^3 - V^3))`. -/
def doublePt (a U V W : R) : R × R × R :=
  (V * (a * W ^ 3 - U ^ 3), U * (V ^ 3 - a * W ^ 3), W * (U ^ 3 - V ^ 3))

/-- Projective short-Weierstrass doubling on `Y^2 * Z = X^3 + b * Z^3` for `b = -432 * a^2`:
`(2 * X * Y * (Y^2 - 9 * b * Z^2), Y^4 + 18 * b * Y^2 * Z^2 - 27 * b^2 * Z^4, 8 * Y^3 * Z)`. -/
def weierstrassDouble (a X Y Z : R) : R × R × R :=
  let b : R := -432 * a ^ 2
  (2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2),
   Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4,
   8 * Y ^ 3 * Z)

/-- Exact polynomial identity linking the twisted Fermat-Hessian cubic and Weierstrass equations. -/
theorem twisted_hessian_weierstrass_poly_id (a U V W : R) :
    (36 * a * (U - V)) ^ 2 * (U + V) - ((-12 * a * W) ^ 3 - 432 * a ^ 2 * (U + V) ^ 3) =
      1728 * a ^ 2 * (U ^ 3 + V ^ 3 + a * W ^ 3) := by
  ring

/-- Forward birational map sends every point on `U^3 + V^3 + a * W^3 = 0` onto
`Y^2 * Z = X^3 - 432 * a^2 * Z^3`. -/
theorem twisted_hessian_to_weierstrass (a U V W : R)
    (h : U ^ 3 + V ^ 3 + a * W ^ 3 = 0) :
    let X := -12 * a * W
    let Y := 36 * a * (U - V)
    let Z := U + V
    Y ^ 2 * Z = X ^ 3 - 432 * a ^ 2 * Z ^ 3 := by
  dsimp only
  linear_combination 1728 * a ^ 2 * h

/-- Packaged form of `twisted_hessian_to_weierstrass` using `toWeierstrass`. -/
theorem toWeierstrass_on_curve (a U V W : R) (h : onTwistedHessian a U V W) :
    let p := toWeierstrass a U V W
    onWeierstrass a p.1 p.2.1 p.2.2 := by
  exact twisted_hessian_to_weierstrass a U V W h

/-- Exact polynomial identity for the inverse birational map. -/
theorem weierstrass_to_twisted_hessian_poly_id (a X Y Z : R) :
    (36 * a * Z + Y) ^ 3 + (36 * a * Z - Y) ^ 3 + a * (-6 * X) ^ 3 =
      216 * a * (Y ^ 2 * Z - (X ^ 3 - 432 * a ^ 2 * Z ^ 3)) := by
  ring

/-- Inverse birational map sends every point on `Y^2 * Z = X^3 - 432 * a^2 * Z^3`
onto `U^3 + V^3 + a * W^3 = 0`. -/
theorem weierstrass_to_twisted_hessian (a X Y Z : R)
    (h : Y ^ 2 * Z = X ^ 3 - 432 * a ^ 2 * Z ^ 3) :
    let p := fromWeierstrass a X Y Z
    onTwistedHessian a p.1 p.2.1 p.2.2 := by
  dsimp only [fromWeierstrass, onTwistedHessian]
  linear_combination 216 * a * h

/-- Round-trip composition `fromWeierstrass ∘ toWeierstrass` scales every triple by `72 * a`. -/
theorem fromWeierstrass_toWeierstrass (a U V W : R) :
    let p := toWeierstrass a U V W
    fromWeierstrass a p.1 p.2.1 p.2.2 = (72 * a * U, 72 * a * V, 72 * a * W) := by
  dsimp only [toWeierstrass, fromWeierstrass]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Round-trip composition `toWeierstrass ∘ fromWeierstrass` scales every triple by `72 * a`. -/
theorem toWeierstrass_fromWeierstrass (a X Y Z : R) :
    let p := fromWeierstrass a X Y Z
    toWeierstrass a p.1 p.2.1 p.2.2 = (72 * a * X, 72 * a * Y, 72 * a * Z) := by
  dsimp only [toWeierstrass, fromWeierstrass]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Exact polynomial factorization of the twisted-Hessian cubic after Joye-Quisquater doubling. -/
theorem twisted_hessian_double_poly_id (a U V W : R) :
    let U₃ := V * (a * W ^ 3 - U ^ 3)
    let V₃ := U * (V ^ 3 - a * W ^ 3)
    let W₃ := W * (U ^ 3 - V ^ 3)
    U₃ ^ 3 + V₃ ^ 3 + a * W₃ ^ 3 =
      (U ^ 3 + V ^ 3 + a * W ^ 3) * (U ^ 3 - V ^ 3) * (V ^ 3 - a * W ^ 3) * (a * W ^ 3 - U ^ 3) := by
  dsimp only
  ring

/-- Joye-Quisquater doubling preserves the twisted Fermat-Hessian cubic `U^3 + V^3 + a * W^3 = 0`. -/
theorem twisted_hessian_double_on_curve (a U V W : R)
    (h : U ^ 3 + V ^ 3 + a * W ^ 3 = 0) :
    let U₃ := V * (a * W ^ 3 - U ^ 3)
    let V₃ := U * (V ^ 3 - a * W ^ 3)
    let W₃ := W * (U ^ 3 - V ^ 3)
    U₃ ^ 3 + V₃ ^ 3 + a * W₃ ^ 3 = 0 := by
  dsimp only
  linear_combination (U ^ 3 - V ^ 3) * (V ^ 3 - a * W ^ 3) * (a * W ^ 3 - U ^ 3) * h

/-- Joye-Quisquater doubling agrees projectively (with exact scale factor `373248 * a^3 = 8 * (36 * a)^3`)
with standard short-Weierstrass doubling on `Y^2 * Z = X^3 - 432 * a^2 * Z^3`. -/
theorem toWeierstrass_double_eq_weierstrass_double (a U V W : R)
    (h : U ^ 3 + V ^ 3 + a * W ^ 3 = 0) :
    let d := doublePt a U V W
    let dw := toWeierstrass a d.1 d.2.1 d.2.2
    let p := toWeierstrass a U V W
    let wd := weierstrassDouble a p.1 p.2.1 p.2.2
    wd = (373248 * a ^ 3 * dw.1, 373248 * a ^ 3 * dw.2.1, 373248 * a ^ 3 * dw.2.2) := by
  dsimp only [doublePt, toWeierstrass, weierstrassDouble]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · linear_combination -13436928 * a ^ 4 * (U + V) * h
  · linear_combination 373248 * a ^ 3 * (U - V) * h

/-- Every primitive cube root relation `ω^2 + ω + 1 = 0` implies `ω^3 = 1`. -/
theorem omega_cubed_eq_one (ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Negation `(U, V, W) ↦ (V, U, W)` and CM action `(U, V, W) ↦ (U, V, ω * W)` match
Weierstrass negation `(X, Y, Z) ↦ (X, -Y, Z)` and CM action `(X, Y, Z) ↦ (ω * X, Y, Z)`. -/
theorem twisted_hessian_neg_and_cm (a ω U V W : R) :
    let X := -12 * a * W
    let Y := 36 * a * (U - V)
    let Z := U + V
    toWeierstrass a V U W = (X, -Y, Z) ∧
    toWeierstrass a U V (ω * W) = (ω * X, Y, Z) := by
  dsimp only [toWeierstrass]
  constructor
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Negation `(U, V, W) ↦ (V, U, W)` preserves the twisted Fermat-Hessian cubic. -/
theorem twisted_hessian_neg_preserves_curve (a U V W : R)
    (h : U ^ 3 + V ^ 3 + a * W ^ 3 = 0) :
    V ^ 3 + U ^ 3 + a * W ^ 3 = 0 := by
  linear_combination h

/-- The CM action `(U, V, W) ↦ (U, V, ω * W)` preserves `U^3 + V^3 + a * W^3 = 0`
whenever `ω^2 + ω + 1 = 0`. -/
theorem twisted_hessian_cm_preserves_curve (a ω U V W : R)
    (hω : ω ^ 2 + ω + 1 = 0) (h : U ^ 3 + V ^ 3 + a * W ^ 3 = 0) :
    U ^ 3 + V ^ 3 + a * (ω * W) ^ 3 = 0 := by
  have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one ω hω
  linear_combination h + a * W ^ 3 * hω3

/-- Joye-Quisquater doubling commutes with negation `(U, V, W) ↦ (V, U, W)` up to
overall projective sign `-1`: doubling `(V, U, W)` equals `(-V₃, -U₃, -W₃)`. -/
theorem twisted_hessian_double_neg_comm (a U V W : R) :
    let U₃ := V * (a * W ^ 3 - U ^ 3)
    let V₃ := U * (V ^ 3 - a * W ^ 3)
    let W₃ := W * (U ^ 3 - V ^ 3)
    doublePt a V U W = (-V₃, -U₃, -W₃) := by
  dsimp only [doublePt]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Equivalently, doubling `negPt U V W` equals the coordinatewise negation of
`negPt` applied to `doublePt a U V W`. -/
theorem twisted_hessian_double_neg_comm_packaged (a U V W : R) :
    let n := negPt U V W
    let d := doublePt a U V W
    let nd := negPt d.1 d.2.1 d.2.2
    doublePt a n.1 n.2.1 n.2.2 = (-nd.1, -nd.2.1, -nd.2.2) := by
  exact twisted_hessian_double_neg_comm a U V W

/-- Joye-Quisquater doubling commutes strictly (without even a projective sign change)
with the CM action `(U, V, W) ↦ (U, V, ω * W)` when `ω^2 + ω + 1 = 0`. -/
theorem twisted_hessian_double_cm_comm (a ω U V W : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    let c := cmPt ω U V W
    let d := doublePt a U V W
    doublePt a c.1 c.2.1 c.2.2 = cmPt ω d.1 d.2.1 d.2.2 := by
  have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one ω hω
  dsimp only [cmPt, doublePt]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination V * a * W ^ 3 * hω3
  · linear_combination -U * a * W ^ 3 * hω3
  · ring

/-- The neutral point `O = (1, -1, 0)` lies on the twisted Fermat-Hessian cubic, maps to
the Weierstrass point at infinity `(0, 72 * a, 0)`, and is a fixed point of doubling and CM. -/
theorem twisted_hessian_neutral_identities (a ω : R) :
    onTwistedHessian a 1 (-1) 0 ∧
    toWeierstrass a 1 (-1) 0 = (0, 72 * a, 0) ∧
    doublePt a 1 (-1) 0 = (1, -1, 0) ∧
    cmPt ω 1 (-1) 0 = (1, -1, 0) := by
  dsimp only [onTwistedHessian, toWeierstrass, doublePt, cmPt]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- The nontrivial 3-torsion point `(1, -ω, 0)` lies on `U^3 + V^3 + a * W^3 = 0` and maps
to the Weierstrass 3-torsion point `(0, 36 * a * (1 + ω), 1 - ω)` with `X = 0`. -/
theorem twisted_hessian_three_torsion (a ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    onTwistedHessian a 1 (-ω) 0 ∧
    (toWeierstrass a 1 (-ω) 0).1 = 0 ∧
    doublePt a 1 (-ω) 0 = (ω, -1, 0) := by
  have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one ω hω
  dsimp only [onTwistedHessian, toWeierstrass, doublePt]
  refine ⟨by linear_combination -hω3, by ring, ?_⟩
  refine Prod.ext (by ring) (Prod.ext (by linear_combination -hω3) (by ring))

end GeneralRing

end ECDLP.R905J0
