import Mathlib.Tactic

/-!
# T-9891 (Wave R1086 Step 1): Extended Jacobi Quartic Unified Addition Soundness

Self-contained Lean 4 formalization in `namespace ECDLP.R1086` over arbitrary
commutative rings `[CommRing R]` and fields `[Field K]` of the extended Jacobi
quartic curve model (Billet-Joye 2003 / Hisil-Carter-Dawson 2009):
- Affine model: `y^2 = d * x^4 + 2 * a * x^2 + 1`
- Weighted projective `(1, 2, 1)` model (`x = X / Z`, `y = Y / Z^2`):
  `Y^2 = d * X^4 + 2 * a * X^2 * Z^2 + Z^4`.

Proves:
1. Exact universal `[CommRing R]` cleared-denominator polynomial cofactor identity
   `Y3^2 - (d*X3^4 + 2*a*X3^2*Z3^2 + Z3^4) = C1 * e1 + C2 * e2`;
2. Unconditional projective curve soundness `jacProjAdd_sound_ring` and the target
   field theorem `H1` (`2 != 0`, `d != 0`);
3. Unified doubling soundness `jacProjDbl_sound` (no case split on `P = Q`),
   affine unified addition soundness `jacAdd_affine_sound`, weighted projective
   scaling equivariance, non-square completeness (`forall u, u^2 != d -> Z3 != 0`),
   and exact nonsingularity equivalence `discJac a d != 0 <-> d != 0 /\ 4*a^2 - 4*d != 0`.
-/

namespace ECDLP.R1086

/-- Weighted projective `(1, 2, 1)` extended Jacobi quartic curve equation
`Y^2 = d * X^4 + 2 * a * X^2 * Z^2 + Z^4`. -/
def OnJacobiProj {R : Type*} [CommRing R] (a d X Y Z : R) : Prop :=
  Y ^ 2 = d * X ^ 4 + 2 * a * X ^ 2 * Z ^ 2 + Z ^ 4

/-- Affine extended Jacobi quartic curve equation `y^2 = d * x^4 + 2 * a * x^2 + 1`. -/
def OnJacobi {K : Type*} [Field K] (a d x y : K) : Prop :=
  y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1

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

/-- Explicit polynomial cofactor `C1` multiplying the first curve residual `e1`. -/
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

/-- Explicit polynomial cofactor `C2` multiplying the second curve residual `e2`. -/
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

/-- Discriminant `Delta(J_{a,d}) = 16 * d * (a^2 - d)^2` of the quartic
`d * x^4 + 2 * a * x^2 + 1`. -/
def discJac {K : Type*} [Field K] (a d : K) : K :=
  16 * d * (a ^ 2 - d) ^ 2

/-- 1. Universal `[CommRing R]` cleared-denominator polynomial cofactor identity:
`Y3^2 - (d*X3^4 + 2*a*X3^2*Z3^2 + Z3^4) = C1 * e1 + C2 * e2`, holding in every
characteristic and for all projective inputs without any side conditions. -/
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

/-- 2. Unconditional projective unified addition curve soundness over any `[CommRing R]`. -/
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

/-- 3. Target theorem `ECDLP.R1086.H1`: over any `[Field K]` with `(2 : K) != 0` and
`d != 0`, the extended Jacobi quartic unified addition law outputs a point on `J_{a,d}`
for all projective inputs `(X1, Y1, Z1)` and `(X2, Y2, Z2)`. -/
theorem H1 {K : Type*} [Field K]
    (a d X1 Y1 Z1 X2 Y2 Z2 : K)
    (_h2 : (2 : K) ≠ 0) (_hd : d ≠ 0)
    (h1 : OnJacobiProj a d X1 Y1 Z1)
    (h2 : OnJacobiProj a d X2 Y2 Z2) :
    OnJacobiProj a d
      (jacProjAddX X1 Y1 Z1 X2 Y2 Z2)
      (jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2)
      (jacProjAddZ d X1 Z1 X2 Z2) :=
  jacProjAdd_sound_ring a d X1 Y1 Z1 X2 Y2 Z2 h1 h2

/-- 4. Unified doubling soundness: specializing `P2 = P1` gives curve closure for
doubling without any case split. -/
theorem jacProjDbl_sound {R : Type*} [CommRing R]
    (a d X Y Z : R) (h : OnJacobiProj a d X Y Z) :
    OnJacobiProj a d
      (jacProjAddX X Y Z X Y Z)
      (jacProjAddY a d X Y Z X Y Z)
      (jacProjAddZ d X Z X Z) :=
  jacProjAdd_sound_ring a d X Y Z X Y Z h h

/-- 5. Affine unified addition soundness derived from the cleared-denominator projective
cofactor theorem (`Z1 = Z2 = 1`). -/
theorem jacAdd_affine_sound {K : Type*} [Field K]
    (a d x1 y1 x2 y2 : K)
    (h1 : OnJacobi a d x1 y1)
    (h2 : OnJacobi a d x2 y2)
    (hden : jacDen d x1 x2 ≠ 0) :
    OnJacobi a d (jacAddX d x1 y1 x2 y2) (jacAddY a d x1 y1 x2 y2) := by
  have hp1 : OnJacobiProj a d x1 y1 1 := by
    unfold OnJacobiProj
    unfold OnJacobi at h1
    linear_combination h1
  have hp2 : OnJacobiProj a d x2 y2 1 := by
    unfold OnJacobiProj
    unfold OnJacobi at h2
    linear_combination h2
  have hp3 := jacProjAdd_sound_ring a d x1 y1 1 x2 y2 1 hp1 hp2
  unfold OnJacobiProj jacProjAddX jacProjAddY jacProjAddZ at hp3
  unfold OnJacobi jacAddX jacAddY jacDen at *
  field_simp [hden]
  linear_combination hp3

/-- 6. Weighted projective `(1, 2, 1)` scaling equivariance of `jacProjAdd`. -/
theorem jacProjAdd_scale {R : Type*} [CommRing R]
    (a d t1 t2 X1 Y1 Z1 X2 Y2 Z2 : R) :
    jacProjAddX (t1 * X1) (t1 ^ 2 * Y1) (t1 * Z1) (t2 * X2) (t2 ^ 2 * Y2) (t2 * Z2) =
      (t1 ^ 2 * t2 ^ 2) * jacProjAddX X1 Y1 Z1 X2 Y2 Z2 ∧
    jacProjAddY a d (t1 * X1) (t1 ^ 2 * Y1) (t1 * Z1) (t2 * X2) (t2 ^ 2 * Y2) (t2 * Z2) =
      (t1 ^ 2 * t2 ^ 2) ^ 2 * jacProjAddY a d X1 Y1 Z1 X2 Y2 Z2 ∧
    jacProjAddZ d (t1 * X1) (t1 * Z1) (t2 * X2) (t2 * Z2) =
      (t1 ^ 2 * t2 ^ 2) * jacProjAddZ d X1 Z1 X2 Z2 := by
  unfold jacProjAddX jacProjAddY jacProjAddZ
  exact ⟨by ring, by ring, by ring⟩

/-- 7. Non-square completeness: if `d` is a non-square in `K`, then `jacProjAddZ`
never vanishes for any affine-representable inputs (`Z1 != 0`, `Z2 != 0`). -/
theorem jacProjAddZ_ne_zero_of_nonsquare {K : Type*} [Field K]
    (d X1 Z1 X2 Z2 : K)
    (hnsq : ∀ u : K, u ^ 2 ≠ d)
    (hz1 : Z1 ≠ 0) (hz2 : Z2 ≠ 0) :
    jacProjAddZ d X1 Z1 X2 Z2 ≠ 0 := by
  unfold jacProjAddZ
  intro h0
  by_cases hx : X1 * X2 = 0
  · have hprod : X1 ^ 2 * X2 ^ 2 = 0 := by
      have : X1 ^ 2 * X2 ^ 2 = (X1 * X2) ^ 2 := by ring
      rw [this, hx]
      ring
    have hz0 : Z1 ^ 2 * Z2 ^ 2 = 0 := by
      linear_combination h0 + d * hprod
    exact mul_ne_zero (pow_ne_zero 2 hz1) (pow_ne_zero 2 hz2) hz0
  · apply hnsq ((Z1 * Z2) / (X1 * X2))
    have hx1 : X1 ≠ 0 := left_ne_zero_of_mul hx
    have hx2 : X2 ≠ 0 := right_ne_zero_of_mul hx
    field_simp [hx1, hx2]
    linear_combination h0

/-- 8. Nonsingularity equivalence: for `(2 : K) != 0`, the extended Jacobi quartic
discriminant `discJac a d = 16 * d * (a^2 - d)^2` is nonzero if and only if
`d != 0` and `4 * a^2 - 4 * d != 0` (equivalently `a^2 != d`). -/
theorem nonsingular_iff {K : Type*} [Field K] (a d : K) (h2 : (2 : K) ≠ 0) :
    discJac a d ≠ 0 ↔ d ≠ 0 ∧ 4 * a ^ 2 - 4 * d ≠ 0 := by
  unfold discJac
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hd0
      apply h
      rw [hd0]
      ring
    · intro h40
      apply h
      have had : a ^ 2 - d = 0 := by
        have hfac : 4 * (a ^ 2 - d) = 0 := by linear_combination h40
        rcases mul_eq_zero.mp hfac with h4z | hadz
        · exact absurd h4z h4
        · exact hadz
      rw [had]
      ring
  · rintro ⟨hd, h4ne⟩
    have had : a ^ 2 - d ≠ 0 := by
      intro hz
      apply h4ne
      linear_combination 4 * hz
    exact mul_ne_zero (mul_ne_zero h16 hd) (pow_ne_zero 2 had)

end ECDLP.R1086
