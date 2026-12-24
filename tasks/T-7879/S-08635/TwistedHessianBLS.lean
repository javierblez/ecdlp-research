import Mathlib

/-!
# T-7879 companion: twisted-Hessian birational maps, rotated addition, and doubling

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the BLS12-381 `G_1` twisted-Hessian model and group law:
`U^3 + V^3 + a W^3 = 0` birational to `Y^2 Z = X^3 - 432 a^2 Z^3`.
-/

namespace TwistedHessianBLS

section GeneralRing

variable {R : Type*} [CommRing R]

/-- Twisted Fermat-Hessian cubic `U^3 + V^3 + a W^3 = 0`. -/
def onH (a U V W : R) : Prop :=
  U ^ 3 + V ^ 3 + a * W ^ 3 = 0

/-- Projective Weierstrass curve `Y^2 Z = X^3 - 432 a^2 Z^3`. -/
def onW (a X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 - 432 * a ^ 2 * Z ^ 3

/-- Birational map from Hessian to Weierstrass:
`(U,V,W) |-> (-12 a W, 36 a (U - V), U + V)`. -/
def toW (a U V W : R) : R × R × R :=
  (-12 * a * W, 36 * a * (U - V), U + V)

/-- Inverse birational map from Weierstrass to Hessian:
`(X,Y,Z) |-> (36 a Z + Y, 36 a Z - Y, -6 X)`. -/
def fromW (a X Y Z : R) : R × R × R :=
  (36 * a * Z + Y, 36 * a * Z - Y, -6 * X)

/-- Negation on the twisted Hessian model: `(U,V,W) |-> (V,U,W)`. -/
def negH (U V W : R) : R × R × R :=
  (V, U, W)

/-- CM omega-action `(U,V,W) |-> (U,V,omega*W)`. -/
def cmH (omega U V W : R) : R × R × R :=
  (U, V, omega * W)

/-- Joye-Quisquater doubling: `(V(aW^3-U^3), U(V^3-aW^3), W(U^3-V^3))`. -/
def doubleH (a U V W : R) : R × R × R :=
  (V * (a * W ^ 3 - U ^ 3), U * (V ^ 3 - a * W ^ 3), W * (U ^ 3 - V ^ 3))

/-- Rotated unified twisted-Hessian addition law (in standard coordinates
`(X,Y,Z)=(W,U,V)`), mapped back to `(U,V,W)`. -/
def addH (a U1 V1 W1 U2 V2 W2 : R) : R × R × R :=
  let X1 := W1; let Y1 := U1; let Z1 := V1
  let X2 := W2; let Y2 := U2; let Z2 := V2
  let X3 := Z2 ^ 2 * X1 * Z1 - Y1 ^ 2 * X2 * Y2
  let Y3 := Y2 ^ 2 * Y1 * Z1 - a * X1 ^ 2 * X2 * Z2
  let Z3 := a * X2 ^ 2 * X1 * Y1 - Z1 ^ 2 * Y2 * Z2
  (Y3, Z3, X3)

/-- Forward birational identity: Hessian points map to the Weierstrass curve. -/
theorem h_to_w_on_curve (a U V W : R) (h : onH a U V W) :
    let p := toW a U V W
    onW a p.1 p.2.1 p.2.2 := by
  dsimp only [onH, onW, toW] at h ⊢
  linear_combination 1728 * a ^ 2 * h

/-- Inverse birational identity: Weierstrass points map to the Hessian curve. -/
theorem w_to_h_on_curve (a X Y Z : R) (h : onW a X Y Z) :
    let p := fromW a X Y Z
    onH a p.1 p.2.1 p.2.2 := by
  dsimp only [onH, onW, fromW] at h ⊢
  linear_combination 216 * a * h

/-- Both birational round trips scale projective triples by `72 a`. -/
theorem birational_roundtrip (a U V W X Y Z : R) :
    (let p := toW a U V W
     fromW a p.1 p.2.1 p.2.2 = (72 * a * U, 72 * a * V, 72 * a * W)) ∧
    (let p := fromW a X Y Z
     toW a p.1 p.2.1 p.2.2 = (72 * a * X, 72 * a * Y, 72 * a * Z)) := by
  constructor
  · dsimp only [toW, fromW]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · dsimp only [toW, fromW]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- The rotated addition law preserves the twisted Hessian cubic. -/
theorem addH_on_curve (a U1 V1 W1 U2 V2 W2 : R)
    (h1 : onH a U1 V1 W1) (h2 : onH a U2 V2 W2) :
    let p := addH a U1 V1 W1 U2 V2 W2
    onH a p.1 p.2.1 p.2.2 := by
  dsimp only [onH, addH] at h1 h2 ⊢
  linear_combination
    (a ^ 3 * W1 ^ 3 * W2 ^ 6 + a ^ 2 * U2 ^ 3 * W1 ^ 3 * W2 ^ 3 -
        a * U1 ^ 3 * U2 ^ 3 * W2 ^ 3 + 3 * a * U1 * U2 ^ 2 * V1 * V2 ^ 2 * W1 * W2 ^ 2 +
        a * U2 ^ 3 * V1 ^ 3 * W2 ^ 3 + U2 ^ 6 * V1 ^ 3) * h1 +
      (-a ^ 3 * W1 ^ 6 * W2 ^ 3 - a ^ 2 * V1 ^ 3 * W1 ^ 3 * W2 ^ 3 -
        3 * a * U1 ^ 2 * U2 * V1 ^ 2 * V2 * W1 ^ 2 * W2 - a * U2 ^ 3 * V1 ^ 3 * W1 ^ 3 +
        a * V1 ^ 3 * V2 ^ 3 * W1 ^ 3 - U2 ^ 3 * V1 ^ 6) * h2

/-- Joye-Quisquater doubling preserves the twisted Hessian cubic. -/
theorem doubleH_on_curve (a U V W : R) (h : onH a U V W) :
    let p := doubleH a U V W
    onH a p.1 p.2.1 p.2.2 := by
  dsimp only [onH, doubleH] at h ⊢
  linear_combination (U ^ 3 - V ^ 3) * (V ^ 3 - a * W ^ 3) * (a * W ^ 3 - U ^ 3) * h

/-- Negation `(U,V,W) |-> (V,U,W)` preserves the cubic. -/
theorem negH_on_curve (a U V W : R) (h : onH a U V W) :
    onH a V U W := by
  dsimp only [onH] at h ⊢
  linear_combination h

/-- Any `omega` with `omega^2 + omega + 1 = 0` has `omega^3 = 1`. -/
theorem omega_cubed (omega : R) (h : omega ^ 2 + omega + 1 = 0) :
    omega ^ 3 = 1 := by
  linear_combination (omega - 1) * h

/-- The CM action `(U,V,W) |-> (U,V,omega W)` preserves the cubic. -/
theorem cmH_on_curve (a omega U V W : R) (homega : omega ^ 2 + omega + 1 = 0)
    (h : onH a U V W) :
    onH a U V (omega * W) := by
  have h3 := omega_cubed omega homega
  dsimp only [onH] at h ⊢
  linear_combination h + a * W ^ 3 * h3

/-- Doubling commutes with negation up to projective sign `-1`:
`double(V,U,W) = (-V3,-U3,-W3)`. -/
theorem doubleH_neg_comm (a U V W : R) :
    let p := doubleH a U V W
    doubleH a V U W = (-p.2.1, -p.1, -p.2.2) := by
  dsimp only [doubleH]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Doubling commutes strictly with the CM omega-action. -/
theorem doubleH_cm_comm (a omega U V W : R) (homega : omega ^ 2 + omega + 1 = 0) :
    let c := cmH omega U V W
    let d := doubleH a U V W
    doubleH a c.1 c.2.1 c.2.2 = cmH omega d.1 d.2.1 d.2.2 := by
  have h3 := omega_cubed omega homega
  dsimp only [doubleH, cmH]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination V * a * W ^ 3 * h3
  · linear_combination -U * a * W ^ 3 * h3
  · ring

/-- The neutral point `O = (1,-1,0)` is on the cubic and fixed by doubling/CM. -/
theorem neutral_identities (a omega : R) :
    onH a 1 (-1) 0 ∧ doubleH a 1 (-1) 0 = (1, -1, 0) ∧
      cmH omega 1 (-1) 0 = (1, -1, 0) := by
  dsimp only [onH, doubleH, cmH]
  refine ⟨by ring, ?_, ?_⟩
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end GeneralRing

end TwistedHessianBLS
