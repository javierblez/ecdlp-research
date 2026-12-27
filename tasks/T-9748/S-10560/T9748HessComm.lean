import Mathlib.Tactic

/-!
# T-9748 (Wave R1083 Step 2): Projective Commutativity of Hessian Addition

Standalone zero-sorry Lean 4 formalization in `namespace R1083` proving `H2` over any
`{K : Type*} [Field K]` (all characteristics, purely constructive `[propext, Quot.sound]`):
swapping `(X1, Y1, Z1)` and `(X2, Y2, Z2)` negates all three homogeneous coordinates of
`hessAdd`, together with projective cross-product equivalence `ProjEq`, homogeneous-negation
curve invariance `OnHess D (-X) (-Y) (-Z) ↔ OnHess D X Y Z`, exact affine-ratio equality
`X3(Q,P)/Z3(Q,P) = X3(P,Q)/Z3(P,Q)` and `Y3(Q,P)/Z3(Q,P) = Y3(P,Q)/Z3(P,Q)`, and
projective scaling compatibility.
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

/-- Projective equivalence in `P^2` via pairwise cross-product vanishing. -/
def ProjEq {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : Prop :=
  X1 * Y2 = Y1 * X2 ∧ X1 * Z2 = Z1 * X2 ∧ Y1 * Z2 = Z1 * Y2

/-- Target contract `R1083.H2`: swapping inputs negates all three homogeneous coordinates. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (X1 Y1 Z1 X2 Y2 Z2 : K),
    hessAddX X2 Y2 Z2 X1 Y1 Z1 = -(hessAddX X1 Y1 Z1 X2 Y2 Z2) ∧
    hessAddY X2 Y2 Z2 X1 Y1 Z1 = -(hessAddY X1 Y1 Z1 X2 Y2 Z2) ∧
    hessAddZ X2 Y2 Z2 X1 Y1 Z1 = -(hessAddZ X1 Y1 Z1 X2 Y2 Z2)

/-- `X`-coordinate anti-symmetry over any `[CommRing R]`. -/
theorem hessAddX_comm {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddX X2 Y2 Z2 X1 Y1 Z1 = -(hessAddX X1 Y1 Z1 X2 Y2 Z2) := by
  unfold hessAddX
  ring

/-- `Y`-coordinate anti-symmetry over any `[CommRing R]`. -/
theorem hessAddY_comm {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddY X2 Y2 Z2 X1 Y1 Z1 = -(hessAddY X1 Y1 Z1 X2 Y2 Z2) := by
  unfold hessAddY
  ring

/-- `Z`-coordinate anti-symmetry over any `[CommRing R]`. -/
theorem hessAddZ_comm {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddZ X2 Y2 Z2 X1 Y1 Z1 = -(hessAddZ X1 Y1 Z1 X2 Y2 Z2) := by
  unfold hessAddZ
  ring

/-- Combined purely constructive `[CommRing R]` projective commutativity. -/
theorem h2_ring {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddX X2 Y2 Z2 X1 Y1 Z1 = -(hessAddX X1 Y1 Z1 X2 Y2 Z2) ∧
    hessAddY X2 Y2 Z2 X1 Y1 Z1 = -(hessAddY X1 Y1 Z1 X2 Y2 Z2) ∧
    hessAddZ X2 Y2 Z2 X1 Y1 Z1 = -(hessAddZ X1 Y1 Z1 X2 Y2 Z2) :=
  ⟨hessAddX_comm X1 Y1 Z1 X2 Y2 Z2,
   hessAddY_comm X1 Y1 Z1 X2 Y2 Z2,
   hessAddZ_comm X1 Y1 Z1 X2 Y2 Z2⟩

/-- Exact Wave R1083 Step 2 target theorem over any `[Field K]` (purely constructive). -/
theorem h2_proof {K : Type*} [Field K] : R1083.H2 K := by
  intro X1 Y1 Z1 X2 Y2 Z2
  exact h2_ring X1 Y1 Z1 X2 Y2 Z2

/-- Projective cross-product equivalence `hessAdd(Q, P) ~ hessAdd(P, Q)` in `P^2`. -/
theorem hessAdd_comm_projEq {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    ProjEq
      (hessAddX X2 Y2 Z2 X1 Y1 Z1)
      (hessAddY X2 Y2 Z2 X1 Y1 Z1)
      (hessAddZ X2 Y2 Z2 X1 Y1 Z1)
      (hessAddX X1 Y1 Z1 X2 Y2 Z2)
      (hessAddY X1 Y1 Z1 X2 Y2 Z2)
      (hessAddZ X1 Y1 Z1 X2 Y2 Z2) := by
  unfold ProjEq
  rw [hessAddX_comm, hessAddY_comm, hessAddZ_comm]
  exact ⟨by ring, by ring, by ring⟩

/-- Homogeneous negation `(-X, -Y, -Z)` preserves `OnHess D` identically. -/
theorem onHess_homog_neg_iff {R : Type*} [CommRing R] (D X Y Z : R) :
    OnHess D (-X) (-Y) (-Z) ↔ OnHess D X Y Z := by
  unfold OnHess
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- Exact unconditional affine-ratio commutativity `X3(Q,P)/Z3(Q,P) = X3(P,Q)/Z3(P,Q)` and `Y3/Z3`. -/
theorem hessAdd_comm_affine {K : Type*} [Field K] (X1 Y1 Z1 X2 Y2 Z2 : K) :
    hessAddX X2 Y2 Z2 X1 Y1 Z1 / hessAddZ X2 Y2 Z2 X1 Y1 Z1 =
      hessAddX X1 Y1 Z1 X2 Y2 Z2 / hessAddZ X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddY X2 Y2 Z2 X1 Y1 Z1 / hessAddZ X2 Y2 Z2 X1 Y1 Z1 =
      hessAddY X1 Y1 Z1 X2 Y2 Z2 / hessAddZ X1 Y1 Z1 X2 Y2 Z2 := by
  rw [hessAddX_comm, hessAddY_comm, hessAddZ_comm]
  exact ⟨neg_div_neg_eq _ _, neg_div_neg_eq _ _⟩

/-- Projective scaling invariance of commutativity under `(λ P, μ Q)`. -/
theorem hessAdd_comm_scale {R : Type*} [CommRing R] (lam mu X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddX (mu * X2) (mu * Y2) (mu * Z2) (lam * X1) (lam * Y1) (lam * Z1) =
      -(lam ^ 2 * mu ^ 2 * hessAddX X1 Y1 Z1 X2 Y2 Z2) ∧
    hessAddY (mu * X2) (mu * Y2) (mu * Z2) (lam * X1) (lam * Y1) (lam * Z1) =
      -(lam ^ 2 * mu ^ 2 * hessAddY X1 Y1 Z1 X2 Y2 Z2) ∧
    hessAddZ (mu * X2) (mu * Y2) (mu * Z2) (lam * X1) (lam * Y1) (lam * Z1) =
      -(lam ^ 2 * mu ^ 2 * hessAddZ X1 Y1 Z1 X2 Y2 Z2) := by
  unfold hessAddX hessAddY hessAddZ
  exact ⟨by ring, by ring, by ring⟩

end R1083
