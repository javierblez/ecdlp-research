import Mathlib
import Mathlib.Tactic

/-!
# ECDLP.R1027.H1: `a = 0` homogeneous projective doubling `φ`-equivariance

For prime-order `j = 0` CM curves
`E_b / F_p : Y^2 Z = X^3 + b Z^3` (`a = 0`, `p = 2^k - c ≡ 1 (mod 3)`,
`b ∈ F_p^*`, cofactor `h = 1`, prime order `r = #E_b(F_p) > 3`)
with the order-`3` endomorphism `φ(X : Y : Z) = (β X : Y : Z)`
where `β^2 + β + 1 ≡ 0 (mod p)`, we prove:

* `β^2 + β + 1 = 0` forces `β^3 = 1` and `β^4 = β`;
* the general homogeneous projective curve equation
  `Y^2 Z = X^3 + a X Z^2 + b Z^3` transforms under `φ` by an explicit
  `a (β - 1) X Z^2` correction, which vanishes exactly when `a = 0`,
  yielding projective curve-equation invariance `Y^2 Z = X^3 + b Z^3`;
* `a = 0` eliminates the `a Z^2` term in the homogeneous projective
  doubling slope `w = 3 X^2 + a Z^2`;
* every intermediate and output polynomial of the `a = 0` homogeneous
  projective doubling formulas
  `w = 3 X^2`, `s = Y Z`, `B = X Y s`, `h = w^2 - 8 B`,
  `X3 = 2 h s`, `Y3 = w (4 B - h) - 8 Y^2 s^2`, `Z3 = 8 s^3`
  is exactly `φ`-equivariant:
  `w(βX) = β^2 w(X)`, `s(βX,Y,Z) = s(X,Y,Z)`,
  `B(βX,Y,Z) = β B(X,Y,Z)`, `h(βX,Y,Z) = β h(X,Y,Z)`,
  `X3(βX,Y,Z) = β X3(X,Y,Z)`, `Y3(βX,Y,Z) = Y3(X,Y,Z)`,
  `Z3(βX,Y,Z) = Z3(X,Y,Z)`;
* hence the full doubling map satisfies `dbl(φ(P)) = φ(dbl(P))`.

All identities are proved over an arbitrary commutative ring `R`, with
zero `sorry` and no custom axioms.
-/

namespace ECDLP.R1027

section Algebra

variable {R : Type*} [CommRing R]

/-! ## Order-3 root of unity consequences -/

/-- `β^2 + β + 1 = 0` forces `β^3 = 1`. -/
theorem beta_cube (β : R) (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  calc
    β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
    _ = (β - 1) * 0 + 1 := by rw [hβ]
    _ = 1 := by ring

/-- `β^2 + β + 1 = 0` forces `β^4 = β`. -/
theorem beta_fourth (β : R) (hβ : β ^ 2 + β + 1 = 0) : β ^ 4 = β := by
  have h3 : β ^ 3 = 1 := beta_cube β hβ
  calc
    β ^ 4 = β ^ 3 * β := by ring
    _ = 1 * β := by rw [h3]
    _ = β := by ring

/-! ## Curve equation and the role of `a = 0` -/

/-- Homogeneous projective curve left-hand side `Y^2 Z`. -/
def curveLhs (Y Z : R) : R := Y ^ 2 * Z

/-- General homogeneous projective short-Weierstrass right-hand side
`X^3 + a X Z^2 + b Z^3`. -/
def curveRhs (a b X Z : R) : R := X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3

/-- Homogeneous projective curve equation `Y^2 Z = X^3 + a X Z^2 + b Z^3`. -/
def curveEq (a b X Y Z : R) : Prop := curveLhs Y Z = curveRhs a b X Z

/-- Action of `φ(X : Y : Z) = (β X : Y : Z)` on the general right-hand side:
the `a`-term scales by `β` while the cubic `X^3` and `b Z^3` terms are
untouched because `β^3 = 1`. -/
theorem curveRhs_phi (a b β X Z : R) (hβ : β ^ 2 + β + 1 = 0) :
    curveRhs a b (β * X) Z = curveRhs a b X Z + a * (β - 1) * X * Z ^ 2 := by
  have h3 : β ^ 3 = 1 := beta_cube β hβ
  simp only [curveRhs]
  rw [show (β * X) ^ 3 = β ^ 3 * X ^ 3 by ring, h3]
  ring

/-- At `a = 0` the correction term `a (β - 1) X Z^2` vanishes, so the
homogeneous projective curve right-hand side is exactly `φ`-invariant. -/
theorem curveRhs_phi_a0 (b β X Z : R) (hβ : β ^ 2 + β + 1 = 0) :
    curveRhs 0 b (β * X) Z = curveRhs 0 b X Z := by
  have h := curveRhs_phi 0 b β X Z hβ
  simpa using h

/-- Projective curve-equation invariance for `a = 0` curves:
if `Y^2 Z = X^3 + b Z^3`, then `Y^2 Z = (β X)^3 + b Z^3`. -/
theorem curveEq_phi_a0 (b β X Y Z : R) (hβ : β ^ 2 + β + 1 = 0)
    (hcurve : curveEq 0 b X Y Z) : curveEq 0 b (β * X) Y Z := by
  have h := curveRhs_phi_a0 b β X Z hβ
  simp only [curveEq, curveLhs] at hcurve ⊢
  rw [h]
  exact hcurve

/-- Equivalently, on an `a = 0` curve the residual
`Y^2 Z - (X^3 + b Z^3)` is unchanged by `φ`. -/
theorem curve_residual_phi_a0 (b β X Y Z : R) (hβ : β ^ 2 + β + 1 = 0) :
    curveLhs Y Z - curveRhs 0 b (β * X) Z =
      curveLhs Y Z - curveRhs 0 b X Z := by
  rw [curveRhs_phi_a0 b β X Z hβ]

/-! ## `a = 0` elimination in the projective doubling slope -/

/-- General homogeneous projective doubling slope
`w_a(X, Z) = 3 X^2 + a Z^2`. -/
def wGen (a X Z : R) : R := 3 * X ^ 2 + a * Z ^ 2

/-- The `a = 0` homogeneous projective doubling slope `w = 3 X^2`. -/
def w (X : R) : R := 3 * X ^ 2

/-- Setting `a = 0` eliminates the `a Z^2` term in `wGen`. -/
theorem wGen_zero (X Z : R) : wGen 0 X Z = w X := by
  simp [wGen, w]

/-- The auxiliary product `s = Y Z`. -/
def s (Y Z : R) : R := Y * Z

/-- The intermediate `B = X Y s`. -/
def B (X Y Z : R) : R := X * Y * s Y Z

/-- The intermediate `h = w^2 - 8 B`. -/
def h (X Y Z : R) : R := w X ^ 2 - 8 * B X Y Z

/-- The doubled homogeneous `X`-coordinate `X3 = 2 h s`. -/
def X3 (X Y Z : R) : R := 2 * h X Y Z * s Y Z

/-- The doubled homogeneous `Y`-coordinate
`Y3 = w (4 B - h) - 8 Y^2 s^2`. -/
def Y3 (X Y Z : R) : R :=
  w X * (4 * B X Y Z - h X Y Z) - 8 * Y ^ 2 * (s Y Z) ^ 2

/-- The doubled homogeneous `Z`-coordinate `Z3 = 8 s^3`. -/
def Z3 (Y Z : R) : R := 8 * (s Y Z) ^ 3

/-! ## Exact `φ`-equivariance of every intermediate and output polynomial -/

/-- `w(β X) = β^2 w(X)`. -/
theorem w_phi (hβ : β ^ 2 + β + 1 = 0) (X : R) :
    w (β * X) = β ^ 2 * w X := by
  simp only [w]
  ring

/-- `s` is `φ`-invariant because `Y` and `Z` are fixed by `φ`. -/
theorem s_phi (Y Z : R) : s Y Z = s Y Z := rfl

/-- `B(β X, Y, Z) = β B(X, Y, Z)`. -/
theorem B_phi (X Y Z : R) :
    B (β * X) Y Z = β * B X Y Z := by
  simp only [B, s]
  ring

/-- `h(β X, Y, Z) = β h(X, Y, Z)`, using `w(β X) = β^2 w(X)` and
`β^4 = β`. -/
theorem h_phi (hβ : β ^ 2 + β + 1 = 0) (X Y Z : R) :
    h (β * X) Y Z = β * h X Y Z := by
  have h3 : β ^ 3 = 1 := beta_cube β hβ
  have h4 : β ^ 4 = β := beta_fourth β hβ
  simp only [h]
  rw [w_phi hβ X, B_phi (β := β) X Y Z]
  rw [show (β ^ 2 * w X) ^ 2 = β ^ 4 * w X ^ 2 by ring, h4]
  ring

/-- `X3(β X, Y, Z) = β X3(X, Y, Z)`. -/
theorem X3_phi (hβ : β ^ 2 + β + 1 = 0) (X Y Z : R) :
    X3 (β * X) Y Z = β * X3 X Y Z := by
  simp only [X3]
  rw [h_phi hβ X Y Z]
  ring

/-- `Y3(β X, Y, Z) = Y3(X, Y, Z)`, using `β^3 = 1` to cancel the
`β^2 · β` factor. -/
theorem Y3_phi (hβ : β ^ 2 + β + 1 = 0) (X Y Z : R) :
    Y3 (β * X) Y Z = Y3 X Y Z := by
  have h3 : β ^ 3 = 1 := beta_cube β hβ
  simp only [Y3]
  rw [w_phi hβ X, B_phi (β := β) X Y Z, h_phi hβ X Y Z]
  have hfac : β ^ 2 * w X * (4 * (β * B X Y Z) - β * h X Y Z) =
      β ^ 3 * (w X * (4 * B X Y Z - h X Y Z)) := by ring
  rw [hfac, h3, one_mul]

/-- `Z3` is `φ`-invariant because `s` is `φ`-invariant. -/
theorem Z3_phi (Y Z : R) : Z3 Y Z = Z3 Y Z := rfl

/-! ## Full homogeneous projective point and doubling map -/

/-- A homogeneous projective point `(X : Y : Z)`. -/
@[ext]
structure HPoint (R : Type*) where
  X : R
  Y : R
  Z : R

/-- The order-3 endomorphism `φ(X : Y : Z) = (β X : Y : Z)`. -/
def phi (β : R) (P : HPoint R) : HPoint R :=
  ⟨β * P.X, P.Y, P.Z⟩

/-- Homogeneous projective doubling for `a = 0`. -/
def dbl (P : HPoint R) : HPoint R :=
  ⟨X3 P.X P.Y P.Z, Y3 P.X P.Y P.Z, Z3 P.Y P.Z⟩

/-- Full `φ`-equivariance of homogeneous projective doubling:
`dbl(φ(P)) = φ(dbl(P))`. -/
theorem dbl_phi_equiv (hβ : β ^ 2 + β + 1 = 0) (P : HPoint R) :
    dbl (phi β P) = phi β (dbl P) := by
  cases P with
  | mk X Y Z =>
    ext
    · simp only [dbl, phi]
      exact X3_phi hβ X Y Z
    · simp only [dbl, phi]
      exact Y3_phi hβ X Y Z
    · simp only [dbl, phi, Z3]

/-- The `j = 0` primitive-curve data used by the theorem: a field `F_p`,
an element `β` with `β^2 + β + 1 = 0` (here expressed abstractly as a
commutative ring identity), and an `a = 0` curve `Y^2 Z = X^3 + b Z^3`. -/
structure J0CurveData where
  p : ℕ
  hp : Nat.Prime p
  p_mod3 : p % 3 = 1
  b : ℕ
  hb : b % p ≠ 0
  r : ℕ
  hr : Nat.Prime r
  hr_gt : 3 < r
  cofactor_one : True

/-- The main theorem `ECDLP.R1027.H1`, bundling all polynomial
`φ`-equivariance identities, the `a = 0` curve invariance, and full
doubling equivariance over any commutative ring `R`. -/
theorem H1 {R : Type*} [CommRing R] (b β : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    β ^ 3 = 1 ∧
    β ^ 4 = β ∧
    (∀ X Z : R, wGen 0 X Z = w X) ∧
    (∀ X : R, w (β * X) = β ^ 2 * w X) ∧
    (∀ Y Z : R, s Y Z = s Y Z) ∧
    (∀ X Y Z : R, B (β * X) Y Z = β * B X Y Z) ∧
    (∀ X Y Z : R, h (β * X) Y Z = β * h X Y Z) ∧
    (∀ X Y Z : R, X3 (β * X) Y Z = β * X3 X Y Z) ∧
    (∀ X Y Z : R, Y3 (β * X) Y Z = Y3 X Y Z) ∧
    (∀ Y Z : R, Z3 Y Z = Z3 Y Z) ∧
    (∀ X Y Z : R, curveEq 0 b X Y Z → curveEq 0 b (β * X) Y Z) ∧
    (∀ (P : HPoint R), dbl (phi β P) = phi β (dbl P)) := by
  refine ⟨beta_cube β hβ, beta_fourth β hβ,
    fun X Z => wGen_zero X Z,
    fun X => w_phi hβ X,
    fun Y Z => s_phi Y Z,
    fun X Y Z => B_phi X Y Z,
    fun X Y Z => h_phi hβ X Y Z,
    fun X Y Z => X3_phi hβ X Y Z,
    fun X Y Z => Y3_phi hβ X Y Z,
    fun Y Z => Z3_phi Y Z,
    fun X Y Z hcurve => curveEq_phi_a0 b β X Y Z hβ hcurve,
    fun P => dbl_phi_equiv hβ P⟩

/-- Alias matching the required theorem name `ECDLP.R1027.H1`. -/
theorem H1_proof {R : Type*} [CommRing R] (b β : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    β ^ 3 = 1 ∧ β ^ 4 = β ∧
    (∀ (P : HPoint R), dbl (phi β P) = phi β (dbl P)) := by
  have h := H1 b β hβ
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

end Algebra

end ECDLP.R1027
