import Mathlib.Tactic

/-!
# T-9749 (Wave R1083 Step 3): Exact Negation-Equivariance of Projective Hessian Addition

Standalone zero-sorry, purely constructive Lean 4 formalization in `namespace R1083`
proving `H3` over any `{K : Type*} [Field K]` (all characteristics, axioms `[propext, Quot.sound]`
only with zero `Classical.choice`):
for all `D X1 Y1 Z1 X2 Y2 Z2 : K`, Hessian negation `-(X, Y, Z) = (Y, X, Z)` preserves
`OnHess D` and commutes coordinatewise with `hessAdd`, together with tuple-level
involutivity, arbitrary-iterate commutation, exact additive-inverse cancellation
`hessAdd(P, -P) = (Z * (Y^3 - X^3)) · (1, -1, 0)`, and neutral-point self-negation.
-/

namespace R1083

/-- Projective Hessian curve predicate `H_D : X^3 + Y^3 + Z^3 = 3 * D * X * Y * Z`. -/
def OnHess {R : Type*} [CommRing R] (D X Y Z : R) : Prop :=
  X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * D * X * Y * Z

/-- Projective Hessian addition `X`-coordinate `Y1^2 * X2 * Z2 - Y2^2 * X1 * Z1`. -/
def hessAddX {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1

/-- Projective Hessian addition `Y`-coordinate `X1^2 * Y2 * Z2 - X2^2 * Y1 * Z1`. -/
def hessAddY {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1

/-- Projective Hessian addition `Z`-coordinate `Z1^2 * X2 * Y2 - Z2^2 * X1 * Y1`. -/
def hessAddZ {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1

/-- Tuple-level Hessian negation `-(X, Y, Z) = (Y, X, Z)`. -/
def hessNeg {R : Type*} [CommRing R] (P : R × R × R) : R × R × R :=
  (P.2.1, P.1, P.2.2)

/-- Tuple-level projective Hessian addition. -/
def hessAdd {R : Type*} [CommRing R] (P Q : R × R × R) : R × R × R :=
  (hessAddX P.1 P.2.1 P.2.2 Q.1 Q.2.1 Q.2.2,
   hessAddY P.1 P.2.1 P.2.2 Q.1 Q.2.1 Q.2.2,
   hessAddZ P.1 P.2.1 P.2.2 Q.1 Q.2.1 Q.2.2)

/-- Target contract `R1083.H3`: curve preservation and coordinatewise negation-equivariance. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ (D X1 Y1 Z1 X2 Y2 Z2 : K),
    (OnHess D X1 Y1 Z1 → OnHess D Y1 X1 Z1) ∧
    hessAddX Y1 X1 Z1 Y2 X2 Z2 = hessAddY X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddY Y1 X1 Z1 Y2 X2 Z2 = hessAddX X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddZ Y1 X1 Z1 Y2 X2 Z2 = hessAddZ X1 Y1 Z1 X2 Y2 Z2

/-- Negation preserves `OnHess D` over any `[CommRing R]`. -/
theorem onHess_neg_ring {R : Type*} [CommRing R] {D X Y Z : R} (h : OnHess D X Y Z) :
    OnHess D Y X Z := by
  unfold OnHess at h ⊢
  linear_combination h

/-- Exact biconditional `OnHess D Y X Z ↔ OnHess D X Y Z`. -/
theorem onHess_neg_iff {R : Type*} [CommRing R] (D X Y Z : R) :
    OnHess D Y X Z ↔ OnHess D X Y Z :=
  ⟨onHess_neg_ring, onHess_neg_ring⟩

/-- Coordinatewise negation-equivariance on `X`, `Y`, and `Z`. -/
theorem hessAddX_neg {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddX Y1 X1 Z1 Y2 X2 Z2 = hessAddY X1 Y1 Z1 X2 Y2 Z2 := by
  unfold hessAddX hessAddY
  ring

theorem hessAddY_neg {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddY Y1 X1 Z1 Y2 X2 Z2 = hessAddX X1 Y1 Z1 X2 Y2 Z2 := by
  unfold hessAddY hessAddX
  ring

theorem hessAddZ_neg {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddZ Y1 X1 Z1 Y2 X2 Z2 = hessAddZ X1 Y1 Z1 X2 Y2 Z2 := by
  unfold hessAddZ
  ring

/-- Combined purely constructive `[CommRing R]` negation-equivariance. -/
theorem h3_ring {R : Type*} [CommRing R] (D X1 Y1 Z1 X2 Y2 Z2 : R) :
    (OnHess D X1 Y1 Z1 → OnHess D Y1 X1 Z1) ∧
    hessAddX Y1 X1 Z1 Y2 X2 Z2 = hessAddY X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddY Y1 X1 Z1 Y2 X2 Z2 = hessAddX X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddZ Y1 X1 Z1 Y2 X2 Z2 = hessAddZ X1 Y1 Z1 X2 Y2 Z2 :=
  ⟨onHess_neg_ring,
   hessAddX_neg X1 Y1 Z1 X2 Y2 Z2,
   hessAddY_neg X1 Y1 Z1 X2 Y2 Z2,
   hessAddZ_neg X1 Y1 Z1 X2 Y2 Z2⟩

/-- Exact Wave R1083 Step 3 target theorem over any `[Field K]` (purely constructive). -/
theorem h3_proof {K : Type*} [Field K] : R1083.H3 K := by
  intro D X1 Y1 Z1 X2 Y2 Z2
  exact h3_ring D X1 Y1 Z1 X2 Y2 Z2

/-- Tuple-level involution `hessNeg (hessNeg P) = P`. -/
theorem hessNeg_invol {R : Type*} [CommRing R] (P : R × R × R) :
    hessNeg (hessNeg P) = P := by
  rcases P with ⟨X, Y, Z⟩
  rfl

/-- Tuple-level homomorphism `hessAdd (-P) (-Q) = -(hessAdd P Q)`. -/
theorem hessAdd_neg_tuple {R : Type*} [CommRing R] (P Q : R × R × R) :
    hessAdd (hessNeg P) (hessNeg Q) = hessNeg (hessAdd P Q) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  unfold hessAdd hessNeg hessAddX hessAddY hessAddZ
  ext <;> ring

/-- Arbitrary-iterate commutation `hessAdd (hessNeg^[n] P) (hessNeg^[n] Q) = hessNeg^[n] (hessAdd P Q)`. -/
theorem hessAdd_neg_iterate {R : Type*} [CommRing R] (n : ℕ) (P Q : R × R × R) :
    hessAdd (hessNeg^[n] P) (hessNeg^[n] Q) = hessNeg^[n] (hessAdd P Q) := by
  induction n generalizing P Q with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, hessAdd_neg_tuple]

/-- Exact additive-inverse cancellation: `hessAdd(P, -P) = (Z * (Y^3 - X^3)) · (1, -1, 0)`. -/
theorem hessAdd_add_neg_neutral {R : Type*} [CommRing R] (X Y Z : R) :
    hessAddX X Y Z Y X Z = Z * (Y ^ 3 - X ^ 3) * 1 ∧
    hessAddY X Y Z Y X Z = Z * (Y ^ 3 - X ^ 3) * (-1) ∧
    hessAddZ X Y Z Y X Z = Z * (Y ^ 3 - X ^ 3) * 0 := by
  unfold hessAddX hessAddY hessAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- Neutral element `O = (1, -1, 0)` satisfies `-O = (-1) · O`. -/
theorem hessNeg_neutral {R : Type*} [CommRing R] :
    hessNeg ((1 : R), (-1 : R), (0 : R)) = (-1, 1, 0) := by
  rfl

end R1083
