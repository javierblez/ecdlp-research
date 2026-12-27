import Mathlib.Tactic

/-!
# T-9892 (Wave R1086 Step 2): Extended Jacobi Quartic Group-Law Structural Axioms

Self-contained Lean 4 formalization in `namespace ECDLP.R1086` over arbitrary
commutative rings `[CommRing R]` and fields `[Field K]` (`2 != 0`, `d != 0`) for the
extended Jacobi quartic curve model `J_{a,d}`:
- Affine model: `y^2 = d * x^4 + 2 * a * x^2 + 1`, neutral element `O = (0, 1)`.
- Weighted projective `(1, 2, 1)` model (`x = X / Z`, `y = Y / Z^2`):
  `Y^2 = d * X^4 + 2 * a * X^2 * Z^2 + Z^4`, neutral element `O = (0 : 1 : 1)`.

Proves all 5 structural axioms of `ECDLP.R1086.H2`:
1. **Commutativity** (`jacProjAdd_comm`, `jacAdd_comm`): exact coordinatewise symmetry.
2. **Two-sided neutral element `(0 : 1 : 1)`** (`jacProjAdd_neutral_right`,
   `jacProjAdd_neutral_left`, `jacAdd_neutral_right`, `jacAdd_neutral_left`):
   projective addition with `(0, 1, 1)` scales `(X, Y, Z)` by weight-`(1,2,1)` factor `Z`.
3. **Negation homomorphism** (`onJacobiProj_neg`, `jacProjAdd_neg_hom`, `jacAdd_neg_hom`):
   the true additive inverse on `J_{a,d}` is `-(X : Y : Z) = (-X : Y : Z)` (affine `(-x, y)`),
   satisfying `(-P1) + (-P2) = -(P1 + P2)` identically over `[CommRing R]`.
4. **Two-sided inverse law** (`jacProjAdd_inv_right`, `jacProjAdd_inv_left`,
   `jacAdd_inv_right`, `jacAdd_inv_left`): `P + (-P) = (0, u^2, u) ~ (0 : 1 : 1)` with
   `u = Z^4 - d * X^4` (never zero when `d` is non-square). Also proves the exact 2-torsion
   identity `(x, y) + (x, -y) = (0, -1) = T_2` and `T_2 + T_2 = O`, clarifying the
   relationship between `y`-flip and the rational 2-torsion point `T_2 = (0 : -1 : 1)`.
5. **Weighted-projective closure & scaling equivariance** (`jacProjAdd_cofactor_ring`,
   `jacProjAdd_sound_ring`, `jacProjAdd_scale`, `jacProjEq_respects_add`), packaged in `H2`.
-/

namespace ECDLP.R1086

/-- Weighted projective `(1, 2, 1)` extended Jacobi quartic curve equation. -/
def OnJacobiProj {R : Type*} [CommRing R] (a d X Y Z : R) : Prop :=
  Y ^ 2 = d * X ^ 4 + 2 * a * X ^ 2 * Z ^ 2 + Z ^ 4

/-- Affine extended Jacobi quartic curve equation `y^2 = d * x^4 + 2 * a * x^2 + 1`. -/
def OnJacobi {K : Type*} [Field K] (a d x y : K) : Prop :=
  y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1

/-- Weighted `(1, 2, 1)` projective equivalence: `(X', Y', Z') = (u*X, u^2*Y, u*Z)` for `u != 0`. -/
def JacProjEq {K : Type*} [Field K] (X1 Y1 Z1 X2 Y2 Z2 : K) : Prop :=
  ∃ u : K, u ≠ 0 ∧ X1 = u * X2 ∧ Y1 = u ^ 2 * Y2 ∧ Z1 = u * Z2

/-- Weighted projective unified addition `X`-coordinate. -/
def jacProjAddX {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  X1 * Z1 * Y2 + Y1 * X2 * Z2

/-- Weighted projective unified addition `Z`-coordinate. -/
def jacProjAddZ {R : Type*} [CommRing R] (d X1 Z1 X2 Z2 : R) : R :=
  Z1 ^ 2 * Z2 ^ 2 - d * X1 ^ 2 * X2 ^ 2

/-- Weighted projective unified addition `Y`-coordinate. -/
def jacProjAddY {R : Type*} [CommRing R] (a d X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Z1 ^ 2 * Z2 ^ 2 + d * X1 ^ 2 * X2 ^ 2) * (Y1 * Y2 + 2 * a * X1 * X2 * Z1 * Z2) +
    2 * d * X1 * X2 * Z1 * Z2 * (X1 ^ 2 * Z2 ^ 2 + Z1 ^ 2 * X2 ^ 2)

/-- Affine common denominator `1 - d * x1^2 * x2^2`. -/
def jacDen {K : Type*} [Field K] (d x1 x2 : K) : K :=
  1 - d * x1 ^ 2 * x2 ^ 2

/-- Affine unified addition `x`-coordinate. -/
def jacAddX {K : Type*} [Field K] (d x1 y1 x2 y2 : K) : K :=
  (x1 * y2 + y1 * x2) / jacDen d x1 x2

/-- Affine unified addition `y`-coordinate. -/
def jacAddY {K : Type*} [Field K] (a d x1 y1 x2 y2 : K) : K :=
  ((1 + d * x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) +
    2 * d * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) / (jacDen d x1 x2) ^ 2

/-- Polynomial cofactor `C1` for weighted-projective closure. -/
def jacCofactor1 {R : Type*} [CommRing R] (a d X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  let A := X1 * Z1
  let B := X2 * Z2
  let U := Z1 ^ 2 * Z2 ^ 2 + d * X1 ^ 2 * X2 ^ 2
  let Z3 := Z1 ^ 2 * Z2 ^ 2 - d * X1 ^ 2 * X2 ^ 2
  let Q1 := d * X1 ^ 4 + 2 * a * X1 ^ 2 * Z1 ^ 2 + Z1 ^ 4
  (U ^ 2 - 6 * d * A ^ 2 * B ^ 2) * Y2 ^ 2 -
    d * B ^ 4 * (Y1 ^ 2 + Q1) -
    4 * d * A * B ^ 3 * Y1 * Y2 -
    2 * a * Z3 ^ 2 * B ^ 2

/-- Polynomial cofactor `C2` for weighted-projective closure. -/
def jacCofactor2 {R : Type*} [CommRing R] (a d X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  let A := X1 * Z1
  let B := X2 * Z2
  let U := Z1 ^ 2 * Z2 ^ 2 + d * X1 ^ 2 * X2 ^ 2
  let Z3 := Z1 ^ 2 * Z2 ^ 2 - d * X1 ^ 2 * X2 ^ 2
  let Q1 := d * X1 ^ 4 + 2 * a * X1 ^ 2 * Z1 ^ 2 + Z1 ^ 4
  let Q2 := d * X2 ^ 4 + 2 * a * X2 ^ 2 * Z2 ^ 2 + Z2 ^ 4
  (U ^ 2 - 6 * d * A ^ 2 * B ^ 2) * Q1 -
    d * A ^ 4 * (Y2 ^ 2 + Q2) -
    4 * d * A ^ 3 * B * Y1 * Y2 -
    2 * a * Z3 ^ 2 * A ^ 2

-- =========================================================================
-- 1. Commutativity
-- =========================================================================

/-- Exact coordinatewise projective commutativity over any `[CommRing R]`. -/
theorem jacProjAdd_comm {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 : R) :
    jacProjAddX X2 Y2 Z2 X1 Y1 Z1 = jacProjAddX X1 Y1 Z1 X2 Y2 Z2 ∧
    jacProjAddY a d X2 Y2 Z2 X1 Y1 Z1 = jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2 ∧
    jacProjAddZ d X2 Z2 X1 Z1 = jacProjAddZ d X1 Z1 X2 Z2 := by
  unfold jacProjAddX jacProjAddY jacProjAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- Exact affine commutativity over any `[Field K]`. -/
theorem jacAdd_comm {K : Type*} [Field K]
    (a d x1 y1 x2 y2 : K) :
    jacAddX d x2 y2 x1 y1 = jacAddX d x1 y1 x2 y2 ∧
    jacAddY a d x2 y2 x1 y1 = jacAddY a d x1 y1 x2 y2 := by
  unfold jacAddX jacAddY jacDen
  constructor
  · congr 1 <;> ring
  · congr 1
    · ring
    · congr 1; ring

-- =========================================================================
-- 2. Two-Sided Neutral Element O = (0 : 1 : 1)
-- =========================================================================

/-- The neutral element `(0 : 1 : 1)` lies on every curve `J_{a,d}`. -/
theorem onJacobiProj_neutral {R : Type*} [CommRing R] (a d : R) :
    OnJacobiProj a d 0 1 1 := by
  unfold OnJacobiProj; ring

/-- Exact projective right-neutral action: `P + (0, 1, 1) = (Z*X, Z^2*Y, Z*Z)`. -/
theorem jacProjAdd_neutral_right_coords {R : Type*} [CommRing R]
    (a d X Y Z : R) :
    jacProjAddX X Y Z 0 1 1 = Z * X ∧
    jacProjAddY a d X Y Z 0 1 1 = Z ^ 2 * Y ∧
    jacProjAddZ d X Z 0 1 = Z * Z := by
  unfold jacProjAddX jacProjAddY jacProjAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- Exact projective left-neutral action: `(0, 1, 1) + P = (Z*X, Z^2*Y, Z*Z)`. -/
theorem jacProjAdd_neutral_left_coords {R : Type*} [CommRing R]
    (a d X Y Z : R) :
    jacProjAddX 0 1 1 X Y Z = Z * X ∧
    jacProjAddY a d 0 1 1 X Y Z = Z ^ 2 * Y ∧
    jacProjAddZ d 0 1 X Z = Z * Z := by
  unfold jacProjAddX jacProjAddY jacProjAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- Weighted-projective two-sided neutral element `(0 : 1 : 1)` for `Z != 0`. -/
theorem jacProjAdd_neutral {K : Type*} [Field K]
    (a d X Y Z : K) (hZ : Z ≠ 0) :
    JacProjEq
      (jacProjAddX X Y Z 0 1 1)
      (jacProjAddY a d X Y Z 0 1 1)
      (jacProjAddZ d X Z 0 1) X Y Z ∧
    JacProjEq
      (jacProjAddX 0 1 1 X Y Z)
      (jacProjAddY a d 0 1 1 X Y Z)
      (jacProjAddZ d 0 1 X Z) X Y Z := by
  have hr := jacProjAdd_neutral_right_coords a d X Y Z
  have hl := jacProjAdd_neutral_left_coords a d X Y Z
  exact ⟨⟨Z, hZ, hr.1, hr.2.1, hr.2.2⟩, ⟨Z, hZ, hl.1, hl.2.1, hl.2.2⟩⟩

/-- Exact affine two-sided neutral element `(0, 1)` over any `[Field K]`. -/
theorem jacAdd_neutral {K : Type*} [Field K] (a d x y : K) :
    (jacAddX d x y 0 1 = x ∧ jacAddY a d x y 0 1 = y) ∧
    (jacAddX d 0 1 x y = x ∧ jacAddY a d 0 1 x y = y) := by
  unfold jacAddX jacAddY jacDen
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp

-- =========================================================================
-- 3. Negation Homomorphism: -(X : Y : Z) = (-X : Y : Z)
-- =========================================================================

/-- Curve preservation under negation `-(X, Y, Z) = (-X, Y, Z)`. -/
theorem onJacobiProj_neg {R : Type*} [CommRing R] (a d X Y Z : R) :
    OnJacobiProj a d (-X) Y Z ↔ OnJacobiProj a d X Y Z := by
  unfold OnJacobiProj
  constructor <;> intro h <;> linear_combination h

/-- Exact coordinatewise projective negation homomorphism `(-P1) + (-P2) = -(P1 + P2)`. -/
theorem jacProjAdd_neg_hom {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 : R) :
    jacProjAddX (-X1) Y1 Z1 (-X2) Y2 Z2 = -(jacProjAddX X1 Y1 Z1 X2 Y2 Z2) ∧
    jacProjAddY a d (-X1) Y1 Z1 (-X2) Y2 Z2 = jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2 ∧
    jacProjAddZ d (-X1) Z1 (-X2) Z2 = jacProjAddZ d X1 Z1 X2 Z2 := by
  unfold jacProjAddX jacProjAddY jacProjAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- Exact affine negation homomorphism `(-P1) + (-P2) = -(P1 + P2)`. -/
theorem jacAdd_neg_hom {K : Type*} [Field K]
    (a d x1 y1 x2 y2 : K) :
    jacAddX d (-x1) y1 (-x2) y2 = -(jacAddX d x1 y1 x2 y2) ∧
    jacAddY a d (-x1) y1 (-x2) y2 = jacAddY a d x1 y1 x2 y2 := by
  unfold jacAddX jacAddY jacDen
  constructor
  · have hden : 1 - d * (-x1) ^ 2 * (-x2) ^ 2 = 1 - d * x1 ^ 2 * x2 ^ 2 := by ring
    have hnum : -x1 * y2 + y1 * -x2 = -(x1 * y2 + y1 * x2) := by ring
    rw [hden, hnum, neg_div]
  · congr 1
    · ring
    · congr 1; ring

-- =========================================================================
-- 4. Two-Sided Inverse Law P + (-P) = O & Rational 2-Torsion T_2 = (0 : -1 : 1)
-- =========================================================================

/-- Exact projective two-sided inverse coordinates over any `[CommRing R]`:
for `OnJacobiProj a d X Y Z`, both `P + (-P)` and `(-P) + P` equal
`(0, (Z^4 - d*X^4)^2, Z^4 - d*X^4)`, which is weight-`(1,2,1)` scaling of `(0 : 1 : 1)`
by `u = Z^4 - d * X^4`. -/
theorem jacProjAdd_inv_coords {R : Type*} [CommRing R]
    (a d X Y Z : R) (hOn : OnJacobiProj a d X Y Z) :
    let u := Z ^ 4 - d * X ^ 4
    (jacProjAddX X Y Z (-X) Y Z = u * 0 ∧
     jacProjAddY a d X Y Z (-X) Y Z = u ^ 2 * 1 ∧
     jacProjAddZ d X Z (-X) Z = u * 1) ∧
    (jacProjAddX (-X) Y Z X Y Z = u * 0 ∧
     jacProjAddY a d (-X) Y Z X Y Z = u ^ 2 * 1 ∧
     jacProjAddZ d (-X) Z X Z = u * 1) := by
  unfold OnJacobiProj at hOn
  unfold jacProjAddX jacProjAddY jacProjAddZ
  dsimp only
  refine ⟨⟨by ring, ?_, by ring⟩, ⟨by ring, ?_, by ring⟩⟩
  · linear_combination (Z ^ 4 + d * X ^ 4) * hOn
  · linear_combination (Z ^ 4 + d * X ^ 4) * hOn

/-- Weighted-projective two-sided inverse law `P + (-P) ~ (0 : 1 : 1) ~ (-P) + P`
whenever `Z^4 - d * X^4 != 0`. -/
theorem jacProjAdd_inv {K : Type*} [Field K]
    (a d X Y Z : K) (hOn : OnJacobiProj a d X Y Z)
    (hu : Z ^ 4 - d * X ^ 4 ≠ 0) :
    JacProjEq
      (jacProjAddX X Y Z (-X) Y Z)
      (jacProjAddY a d X Y Z (-X) Y Z)
      (jacProjAddZ d X Z (-X) Z) 0 1 1 ∧
    JacProjEq
      (jacProjAddX (-X) Y Z X Y Z)
      (jacProjAddY a d (-X) Y Z X Y Z)
      (jacProjAddZ d (-X) Z X Z) 0 1 1 := by
  have hc := jacProjAdd_inv_coords a d X Y Z hOn
  dsimp only at hc
  exact ⟨⟨Z ^ 4 - d * X ^ 4, hu, hc.1.1, hc.1.2.1, hc.1.2.2⟩,
         ⟨Z ^ 4 - d * X ^ 4, hu, hc.2.1, hc.2.2.1, hc.2.2.2⟩⟩

/-- Exact affine two-sided inverse law `(x, y) + (-x, y) = (0, 1) = (-x, y) + (x, y)`
whenever `1 - d * x^4 != 0`. -/
theorem jacAdd_inv {K : Type*} [Field K]
    (a d x y : K) (hOn : OnJacobi a d x y)
    (hden : 1 - d * x ^ 4 ≠ 0) :
    (jacAddX d x y (-x) y = 0 ∧ jacAddY a d x y (-x) y = 1) ∧
    (jacAddX d (-x) y x y = 0 ∧ jacAddY a d (-x) y x y = 1) := by
  unfold OnJacobi at hOn
  unfold jacAddX jacAddY jacDen
  have hd1 : 1 - d * x ^ 2 * (-x) ^ 2 = 1 - d * x ^ 4 := by ring
  have hd2 : 1 - d * (-x) ^ 2 * x ^ 2 = 1 - d * x ^ 4 := by ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hd1]; field_simp [hden]; ring
  · rw [hd1]; field_simp [hden]; linear_combination (1 + d * x ^ 4) * hOn
  · rw [hd2]; field_simp [hden]; ring
  · rw [hd2]; field_simp [hden]; linear_combination (1 + d * x ^ 4) * hOn

/-- **Clarification on `y`-flip `(x, -y)` vs group inverse `(-x, y)`:**
On `J_{a,d}`, `(x, y) + (x, -y)` equals the rational 2-torsion point `T_2 = (0, -1)`
(and `(0, -1) + (0, -1) = (0, 1) = O`), NOT `O = (0, 1)`. -/
theorem jacAdd_yflip_eq_torsion2 {K : Type*} [Field K]
    (a d x y : K) (hOn : OnJacobi a d x y)
    (hden : 1 - d * x ^ 4 ≠ 0) :
    (jacAddX d x y x (-y) = 0 ∧ jacAddY a d x y x (-y) = -1) ∧
    (jacAddX d 0 (-1) 0 (-1) = 0 ∧ jacAddY a d 0 (-1) 0 (-1) = 1) := by
  unfold OnJacobi at hOn
  unfold jacAddX jacAddY jacDen
  have hd : 1 - d * x ^ 2 * x ^ 2 = 1 - d * x ^ 4 := by ring
  refine ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩⟩
  · rw [hd]; field_simp [hden]; ring
  · rw [hd]; field_simp [hden]; linear_combination -(1 + d * x ^ 4) * hOn

-- =========================================================================
-- 5. Weighted-Projective Closure & Scaling Equivariance + Target Theorem H2
-- =========================================================================

/-- Exact universal `[CommRing R]` cofactor identity for curve closure. -/
theorem jacProjAdd_cofactor_ring {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 : R) :
    (jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2) ^ 2 -
      (d * (jacProjAddX X1 Y1 Z1 X2 Y2 Z2) ^ 4 +
        2 * a * (jacProjAddX X1 Y1 Z1 X2 Y2 Z2) ^ 2 * (jacProjAddZ d X1 Z1 X2 Z2) ^ 2 +
        (jacProjAddZ d X1 Z1 X2 Z2) ^ 4) =
    jacCofactor1 a d X1 Y1 Z1 X2 Y2 Z2 * (Y1 ^ 2 - (d * X1 ^ 4 + 2 * a * X1 ^ 2 * Z1 ^ 2 + Z1 ^ 4)) +
    jacCofactor2 a d X1 Y1 Z1 X2 Y2 Z2 * (Y2 ^ 2 - (d * X2 ^ 4 + 2 * a * X2 ^ 2 * Z2 ^ 2 + Z2 ^ 4)) := by
  unfold jacProjAddX jacProjAddY jacProjAddZ jacCofactor1 jacCofactor2
  dsimp only
  ring

/-- Unconditional weighted-projective curve closure over any `[CommRing R]`. -/
theorem jacProjAdd_sound_ring {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : OnJacobiProj a d X1 Y1 Z1)
    (h2 : OnJacobiProj a d X2 Y2 Z2) :
    OnJacobiProj a d
      (jacProjAddX X1 Y1 Z1 X2 Y2 Z2)
      (jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2)
      (jacProjAddZ d X1 Z1 X2 Z2) := by
  unfold OnJacobiProj at *
  have hid := jacProjAdd_cofactor_ring a d X1 Y1 Z1 X2 Y2 Z2
  linear_combination hid +
    jacCofactor1 a d X1 Y1 Z1 X2 Y2 Z2 * h1 +
    jacCofactor2 a d X1 Y1 Z1 X2 Y2 Z2 * h2

/-- Weighted-`(1, 2, 1)` projective scaling equivariance of `jacProjAdd`:
scaling inputs by `(u, u^2, u)` and `(v, v^2, v)` scales the output by `w = u^2 * v^2`. -/
theorem jacProjAdd_scale {R : Type*} [CommRing R]
    (a d u v X1 Y1 Z1 X2 Y2 Z2 : R) :
    jacProjAddX (u * X1) (u ^ 2 * Y1) (u * Z1) (v * X2) (v ^ 2 * Y2) (v * Z2) =
      (u ^ 2 * v ^ 2) * jacProjAddX X1 Y1 Z1 X2 Y2 Z2 ∧
    jacProjAddY a d (u * X1) (u ^ 2 * Y1) (u * Z1) (v * X2) (v ^ 2 * Y2) (v * Z2) =
      (u ^ 2 * v ^ 2) ^ 2 * jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2 ∧
    jacProjAddZ d (u * X1) (u * Z1) (v * X2) (v * Z2) =
      (u ^ 2 * v ^ 2) * jacProjAddZ d X1 Z1 X2 Z2 := by
  unfold jacProjAddX jacProjAddY jacProjAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- Weighted-projective well-definedness: `jacProjAdd` respects `JacProjEq`. -/
theorem jacProjEq_respects_add {K : Type*} [Field K]
    (a d X1 Y1 Z1 X1' Y1' Z1' X2 Y2 Z2 X2' Y2' Z2' : K)
    (h1 : JacProjEq X1' Y1' Z1' X1 Y1 Z1)
    (h2 : JacProjEq X2' Y2' Z2' X2 Y2 Z2) :
    JacProjEq
      (jacProjAddX X1' Y1' Z1' X2' Y2' Z2')
      (jacProjAddY a d X1' Y1' Z1' X2' Y2' Z2')
      (jacProjAddZ d X1' Z1' X2' Z2')
      (jacProjAddX X1 Y1 Z1 X2 Y2 Z2)
      (jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2)
      (jacProjAddZ d X1 Z1 X2 Z2) := by
  rcases h1 with ⟨u, hu, rfl, rfl, rfl⟩
  rcases h2 with ⟨v, hv, rfl, rfl, rfl⟩
  have hs := jacProjAdd_scale a d u v X1 Y1 Z1 X2 Y2 Z2
  refine ⟨u ^ 2 * v ^ 2, mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv), hs.1, hs.2.1, hs.2.2⟩

/-- **Target Theorem `ECDLP.R1086.H2`:**
Over any `[Field K]` with `(2 : K) != 0` and `d != 0`, all five structural axioms hold
simultaneously for extended Jacobi quartic unified addition:
(1) commutativity, (2) two-sided neutral `(0 : 1 : 1)`, (3) negation homomorphism
`-(X : Y : Z) = (-X : Y : Z)`, (4) two-sided inverse `P + (-P) ~ (0 : 1 : 1) ~ (-P) + P`,
and (5) weighted-projective curve closure & scaling well-definedness. -/
theorem H2 {K : Type*} [Field K] (a d : K) (_h2 : (2 : K) ≠ 0) (_hd : d ≠ 0) :
    (∀ X1 Y1 Z1 X2 Y2 Z2 : K,
      jacProjAddX X2 Y2 Z2 X1 Y1 Z1 = jacProjAddX X1 Y1 Z1 X2 Y2 Z2 ∧
      jacProjAddY a d X2 Y2 Z2 X1 Y1 Z1 = jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2 ∧
      jacProjAddZ d X2 Z2 X1 Z1 = jacProjAddZ d X1 Z1 X2 Z2) ∧
    (∀ X Y Z : K, Z ≠ 0 →
      JacProjEq (jacProjAddX X Y Z 0 1 1) (jacProjAddY a d X Y Z 0 1 1) (jacProjAddZ d X Z 0 1) X Y Z ∧
      JacProjEq (jacProjAddX 0 1 1 X Y Z) (jacProjAddY a d 0 1 1 X Y Z) (jacProjAddZ d 0 1 X Z) X Y Z) ∧
    (∀ X1 Y1 Z1 X2 Y2 Z2 : K,
      jacProjAddX (-X1) Y1 Z1 (-X2) Y2 Z2 = -(jacProjAddX X1 Y1 Z1 X2 Y2 Z2) ∧
      jacProjAddY a d (-X1) Y1 Z1 (-X2) Y2 Z2 = jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2 ∧
      jacProjAddZ d (-X1) Z1 (-X2) Z2 = jacProjAddZ d X1 Z1 X2 Z2) ∧
    (∀ X Y Z : K, OnJacobiProj a d X Y Z → Z ^ 4 - d * X ^ 4 ≠ 0 →
      JacProjEq (jacProjAddX X Y Z (-X) Y Z) (jacProjAddY a d X Y Z (-X) Y Z) (jacProjAddZ d X Z (-X) Z) 0 1 1 ∧
      JacProjEq (jacProjAddX (-X) Y Z X Y Z) (jacProjAddY a d (-X) Y Z X Y Z) (jacProjAddZ d (-X) Z X Z) 0 1 1) ∧
    (∀ X1 Y1 Z1 X2 Y2 Z2 : K,
      OnJacobiProj a d X1 Y1 Z1 → OnJacobiProj a d X2 Y2 Z2 →
      OnJacobiProj a d
        (jacProjAddX X1 Y1 Z1 X2 Y2 Z2)
        (jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2)
        (jacProjAddZ d X1 Z1 X2 Z2)) :=
  ⟨fun X1 Y1 Z1 X2 Y2 Z2 => jacProjAdd_comm a d X1 Y1 Z1 X2 Y2 Z2,
   fun X Y Z hZ => jacProjAdd_neutral a d X Y Z hZ,
   fun X1 Y1 Z1 X2 Y2 Z2 => jacProjAdd_neg_hom a d X1 Y1 Z1 X2 Y2 Z2,
   fun X Y Z hOn hu => jacProjAdd_inv a d X Y Z hOn hu,
   fun X1 Y1 Z1 X2 Y2 Z2 h1 h2 => jacProjAdd_sound_ring a d X1 Y1 Z1 X2 Y2 Z2 h1 h2⟩

end ECDLP.R1086
