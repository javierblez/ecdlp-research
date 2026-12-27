import Mathlib.Tactic

/-!
# T-9747 (Wave R1083 Step 1): Pure Polynomial Curve Soundness of Projective Hessian Addition

Standalone zero-sorry, purely constructive Lean 4 formalization in `namespace R1083`
proving `H1` over any `{K : Type*} [Field K]` (all characteristics, zero nonzero side
conditions, axioms `[propext, Quot.sound]` only):
for all `D X1 Y1 Z1 X2 Y2 Z2 : K`,
  `OnHess D X1 Y1 Z1 → OnHess D X2 Y2 Z2 → OnHess D (hessAddX ...) (hessAddY ...) (hessAddZ ...)`,
via the exact universal `[CommRing R]` polynomial cofactor identity
  `X3^3 + Y3^3 + Z3^3 - 3 * D * X3 * Y3 * Z3 = P1 * h1 + P2 * h2`,
together with projective commutativity, negation-equivariance under `-(X, Y, Z) = (Y, X, Z)`,
projective scaling homogeneity, neutral element `(1, -1, 0)` compatibility, cyclic
permutation equivariance, and self-sum vanishing.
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

/-- Target contract `R1083.H1`: pure polynomial curve soundness of projective Hessian addition. -/
def H1 (K : Type*) [Field K] : Prop :=
  ∀ (D X1 Y1 Z1 X2 Y2 Z2 : K),
    OnHess D X1 Y1 Z1 → OnHess D X2 Y2 Z2 →
    OnHess D
      (hessAddX X1 Y1 Z1 X2 Y2 Z2)
      (hessAddY X1 Y1 Z1 X2 Y2 Z2)
      (hessAddZ X1 Y1 Z1 X2 Y2 Z2)

/-- Exact universal `[CommRing R]` polynomial cofactor identity for projective Hessian addition. -/
theorem hessAdd_cofactor_ring {R : Type*} [CommRing R] (D X1 Y1 Z1 X2 Y2 Z2 : R) :
    (hessAddX X1 Y1 Z1 X2 Y2 Z2) ^ 3 +
      (hessAddY X1 Y1 Z1 X2 Y2 Z2) ^ 3 +
      (hessAddZ X1 Y1 Z1 X2 Y2 Z2) ^ 3 -
      3 * D * (hessAddX X1 Y1 Z1 X2 Y2 Z2) *
        (hessAddY X1 Y1 Z1 X2 Y2 Z2) *
        (hessAddZ X1 Y1 Z1 X2 Y2 Z2) =
    (X1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 + Y1 ^ 3 * X2 ^ 3 * Z2 ^ 3 + Z1 ^ 3 * X2 ^ 3 * Y2 ^ 3 -
        3 * X1 * Y1 * Z1 * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 2) *
      (X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 - 3 * D * X1 * Y1 * Z1) -
    (X2 ^ 3 * Y1 ^ 3 * Z1 ^ 3 + Y2 ^ 3 * X1 ^ 3 * Z1 ^ 3 + Z2 ^ 3 * X1 ^ 3 * Y1 ^ 3 -
        3 * X2 * Y2 * Z2 * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 2) *
      (X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 - 3 * D * X2 * Y2 * Z2) := by
  unfold hessAddX hessAddY hessAddZ
  ring

/-- Pure polynomial curve soundness over any `[CommRing R]` (all characteristics, no side conditions). -/
theorem hessAdd_sound_ring {R : Type*} [CommRing R] {D X1 Y1 Z1 X2 Y2 Z2 : R}
    (h1 : OnHess D X1 Y1 Z1) (h2 : OnHess D X2 Y2 Z2) :
    OnHess D
      (hessAddX X1 Y1 Z1 X2 Y2 Z2)
      (hessAddY X1 Y1 Z1 X2 Y2 Z2)
      (hessAddZ X1 Y1 Z1 X2 Y2 Z2) := by
  have hc := hessAdd_cofactor_ring D X1 Y1 Z1 X2 Y2 Z2
  unfold OnHess at h1 h2 ⊢
  linear_combination hc +
    (X1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 + Y1 ^ 3 * X2 ^ 3 * Z2 ^ 3 + Z1 ^ 3 * X2 ^ 3 * Y2 ^ 3 -
      3 * X1 * Y1 * Z1 * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 2) * h1 -
    (X2 ^ 3 * Y1 ^ 3 * Z1 ^ 3 + Y2 ^ 3 * X1 ^ 3 * Z1 ^ 3 + Z2 ^ 3 * X1 ^ 3 * Y1 ^ 3 -
      3 * X2 * Y2 * Z2 * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 2) * h2

/-- Exact Wave R1083 Step 1 target theorem over any `[Field K]` (purely constructive). -/
theorem h1_proof {K : Type*} [Field K] : R1083.H1 K := by
  intro D X1 Y1 Z1 X2 Y2 Z2 h1 h2
  exact hessAdd_sound_ring h1 h2

/-- Projective commutativity: swapping inputs negates all three homogeneous coordinates. -/
theorem hessAdd_comm_neg {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddX X2 Y2 Z2 X1 Y1 Z1 = -(hessAddX X1 Y1 Z1 X2 Y2 Z2) ∧
    hessAddY X2 Y2 Z2 X1 Y1 Z1 = -(hessAddY X1 Y1 Z1 X2 Y2 Z2) ∧
    hessAddZ X2 Y2 Z2 X1 Y1 Z1 = -(hessAddZ X1 Y1 Z1 X2 Y2 Z2) := by
  unfold hessAddX hessAddY hessAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- Exact negation-equivariance under Hessian negation `-(X, Y, Z) = (Y, X, Z)`. -/
theorem hessAdd_neg_equiv {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddX Y1 X1 Z1 Y2 X2 Z2 = hessAddY X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddY Y1 X1 Z1 Y2 X2 Z2 = hessAddX X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddZ Y1 X1 Z1 Y2 X2 Z2 = hessAddZ X1 Y1 Z1 X2 Y2 Z2 := by
  unfold hessAddX hessAddY hessAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- Projective degree-`(2, 2)` scaling homogeneity of `hessAdd`. -/
theorem hessAdd_scale {R : Type*} [CommRing R] (lam mu X1 Y1 Z1 X2 Y2 Z2 : R) :
    hessAddX (lam * X1) (lam * Y1) (lam * Z1) (mu * X2) (mu * Y2) (mu * Z2) =
      lam ^ 2 * mu ^ 2 * hessAddX X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddY (lam * X1) (lam * Y1) (lam * Z1) (mu * X2) (mu * Y2) (mu * Z2) =
      lam ^ 2 * mu ^ 2 * hessAddY X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddZ (lam * X1) (lam * Y1) (lam * Z1) (mu * X2) (mu * Y2) (mu * Z2) =
      lam ^ 2 * mu ^ 2 * hessAddZ X1 Y1 Z1 X2 Y2 Z2 := by
  unfold hessAddX hessAddY hessAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- The neutral element `O = (1, -1, 0)` lies on `H_D` and acts as projective identity `(-Z) · P`. -/
theorem hessAdd_neutral {R : Type*} [CommRing R] (D X Y Z : R) :
    OnHess D 1 (-1) 0 ∧
    hessAddX X Y Z 1 (-1) 0 = (-Z) * X ∧
    hessAddY X Y Z 1 (-1) 0 = (-Z) * Y ∧
    hessAddZ X Y Z 1 (-1) 0 = (-Z) * Z := by
  unfold OnHess hessAddX hessAddY hessAddZ
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Cyclic coordinate permutation `(X, Y, Z) ↦ (Y, Z, X)` preserves `H_D` and commutes with `hessAdd`. -/
theorem hessAdd_cyclic_equiv {R : Type*} [CommRing R] (D X1 Y1 Z1 X2 Y2 Z2 : R) :
    (OnHess D Y1 Z1 X1 ↔ OnHess D X1 Y1 Z1) ∧
    hessAddX Y1 Z1 X1 Y2 Z2 X2 = hessAddZ X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddY Y1 Z1 X1 Y2 Z2 X2 = hessAddX X1 Y1 Z1 X2 Y2 Z2 ∧
    hessAddZ Y1 Z1 X1 Y2 Z2 X2 = hessAddY X1 Y1 Z1 X2 Y2 Z2 := by
  unfold OnHess hessAddX hessAddY hessAddZ
  have h1 : Y1 ^ 3 + Z1 ^ 3 + X1 ^ 3 = X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 := by ring
  have h2 : 3 * D * Y1 * Z1 * X1 = 3 * D * X1 * Y1 * Z1 := by ring
  rw [h1, h2]
  exact ⟨Iff.rfl, by ring, by ring, by ring⟩

/-- Self-sum vanishes identically (showing why doubling uses the rotated/dedicated formula). -/
theorem hessAdd_self_zero {R : Type*} [CommRing R] (X Y Z : R) :
    hessAddX X Y Z X Y Z = 0 ∧
    hessAddY X Y Z X Y Z = 0 ∧
    hessAddZ X Y Z X Y Z = 0 := by
  unfold hessAddX hessAddY hessAddZ
  exact ⟨by ring, by ring, by ring⟩

end R1083
