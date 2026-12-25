import Mathlib.Tactic

/-!
# T-9447 (`ECDLP.R1072.H1`): Jacobian-to-Affine Correspondence and Weighted Scaling Invariance

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R1072` (Wave R1072 on `T-0001`):
1. Unconditional `[CommRing R]` weighted scaling invariance and affine lifting into
   weighted-projective Jacobian coordinates `Y^2 = X^3 + a*X*Z^4 + b*Z^6`.
2. Exact reduction contract `ECDLP.R1072.H1` over any `[Field F]`.
3. Exact iff correspondence for `Z ≠ 0`, invariance of affine projection under weighted
   scaling, exact equivalence-class theorem (same affine point iff related by a nonzero
   weight `(lam^2, lam^3, lam)` scaling), negation equivariance, monoid action, roundtrip,
   and `Z = 0` infinity locus `Y^2 = X^3`.
-/

namespace ECDLP.R1072

/-- Unconditional `[CommRing R]` weighted scaling invariance on the Jacobian curve
`Y^2 = X^3 + a*X*Z^4 + b*Z^6`. -/
theorem jac_scale_closure {R : Type*} [CommRing R] (a b X Y Z lam : R)
    (hJ : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    (lam ^ 3 * Y) ^ 2 =
      (lam ^ 2 * X) ^ 3 + a * (lam ^ 2 * X) * (lam * Z) ^ 4 + b * (lam * Z) ^ 6 := by
  calc
    (lam ^ 3 * Y) ^ 2 = lam ^ 6 * Y ^ 2 := by ring
    _ = lam ^ 6 * (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) := by rw [hJ]
    _ = (lam ^ 2 * X) ^ 3 + a * (lam ^ 2 * X) * (lam * Z) ^ 4 + b * (lam * Z) ^ 6 := by ring

/-- Jacobian-to-affine correspondence over any `[Field F]` for `Z ≠ 0`. -/
theorem jac_to_aff_soundness {F : Type*} [Field F] (a b X Y Z : F)
    (hZ : Z ≠ 0)
    (hJ : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    (Y / Z ^ 3) ^ 2 = (X / Z ^ 2) ^ 3 + a * (X / Z ^ 2) + b := by
  have hZ6 : Z ^ 6 ≠ 0 := pow_ne_zero 6 hZ
  apply mul_right_cancel₀ hZ6
  have hL : (Y / Z ^ 3) ^ 2 * Z ^ 6 = Y ^ 2 := by
    field_simp [hZ]
  have hR : ((X / Z ^ 2) ^ 3 + a * (X / Z ^ 2) + b) * Z ^ 6 =
      X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6 := by
    field_simp [hZ]
  rw [hL, hR]
  exact hJ

/-- Exact reduction contract `ECDLP.R1072.H1`: over any `[Field F]`, given `Z ≠ 0` and
`Y^2 = X^3 + a*X*Z^4 + b*Z^6`, both the affine projection `(X / Z^2, Y / Z^3)` lies on
`y^2 = x^3 + a*x + b` and any weighted scaling `(lam^2 * X, lam^3 * Y, lam * Z)` lies on
the Jacobian curve. -/
theorem H1 {F : Type*} [Field F] (a b X Y Z lam : F)
    (hZ : Z ≠ 0)
    (hJ : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    (Y / Z ^ 3) ^ 2 = (X / Z ^ 2) ^ 3 + a * (X / Z ^ 2) + b ∧
    (lam ^ 3 * Y) ^ 2 =
      (lam ^ 2 * X) ^ 3 + a * (lam ^ 2 * X) * (lam * Z) ^ 4 + b * (lam * Z) ^ 6 :=
  ⟨jac_to_aff_soundness a b X Y Z hZ hJ, jac_scale_closure a b X Y Z lam hJ⟩

/-- Unconditional `[CommRing R]` lifting of an affine point `(x, y)` to Jacobian
coordinates `(x * Z^2, y * Z^3, Z)` for any `Z`. -/
theorem aff_to_jac_soundness {R : Type*} [CommRing R] (a b x y Z : R)
    (hA : y ^ 2 = x ^ 3 + a * x + b) :
    (y * Z ^ 3) ^ 2 =
      (x * Z ^ 2) ^ 3 + a * (x * Z ^ 2) * Z ^ 4 + b * Z ^ 6 := by
  calc
    (y * Z ^ 3) ^ 2 = Z ^ 6 * y ^ 2 := by ring
    _ = Z ^ 6 * (x ^ 3 + a * x + b) := by rw [hA]
    _ = (x * Z ^ 2) ^ 3 + a * (x * Z ^ 2) * Z ^ 4 + b * Z ^ 6 := by ring

/-- Exact iff characterization between Jacobian and affine curve membership for `Z ≠ 0`. -/
theorem jac_iff_aff {F : Type*} [Field F] (a b X Y Z : F) (hZ : Z ≠ 0) :
    Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6 ↔
      (Y / Z ^ 3) ^ 2 = (X / Z ^ 2) ^ 3 + a * (X / Z ^ 2) + b := by
  constructor
  · exact jac_to_aff_soundness a b X Y Z hZ
  · intro hA
    have hL := aff_to_jac_soundness a b (X / Z ^ 2) (Y / Z ^ 3) Z hA
    have hx : X / Z ^ 2 * Z ^ 2 = X := div_mul_cancel₀ X (pow_ne_zero 2 hZ)
    have hy : Y / Z ^ 3 * Z ^ 3 = Y := div_mul_cancel₀ Y (pow_ne_zero 3 hZ)
    rwa [hx, hy] at hL

/-- Weighted scaling leaves the affine projection `(X / Z^2, Y / Z^3)` strictly invariant
whenever `lam ≠ 0` and `Z ≠ 0`. -/
theorem jac_scale_aff_invariant {F : Type*} [Field F] (X Y Z lam : F)
    (hZ : Z ≠ 0) (hlam : lam ≠ 0) :
    (lam ^ 2 * X) / (lam * Z) ^ 2 = X / Z ^ 2 ∧
    (lam ^ 3 * Y) / (lam * Z) ^ 3 = Y / Z ^ 3 := by
  constructor <;> field_simp [hZ, hlam]

/-- Exact Jacobian equivalence-class theorem: two finite Jacobian triples `(X1, Y1, Z1)` and
`(X2, Y2, Z2)` (`Z1 ≠ 0`, `Z2 ≠ 0`) project to the same affine point iff there exists a
nonzero scalar `lam` such that `(X2, Y2, Z2) = (lam^2 * X1, lam^3 * Y1, lam * Z1)`. -/
theorem jac_equiv_iff_same_aff {F : Type*} [Field F]
    (X1 Y1 Z1 X2 Y2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) :
    (X1 / Z1 ^ 2 = X2 / Z2 ^ 2 ∧ Y1 / Z1 ^ 3 = Y2 / Z2 ^ 3) ↔
      ∃ lam : F, lam ≠ 0 ∧ X2 = lam ^ 2 * X1 ∧ Y2 = lam ^ 3 * Y1 ∧ Z2 = lam * Z1 := by
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨Z2 / Z1, div_ne_zero hZ2 hZ1, ?_, ?_, ?_⟩
    · have h1 : X2 = (X1 / Z1 ^ 2) * Z2 ^ 2 := by
        rw [hx, div_mul_cancel₀ X2 (pow_ne_zero 2 hZ2)]
      rw [h1]
      field_simp [hZ1]
    · have h2 : Y2 = (Y1 / Z1 ^ 3) * Z2 ^ 3 := by
        rw [hy, div_mul_cancel₀ Y2 (pow_ne_zero 3 hZ2)]
      rw [h2]
      field_simp [hZ1]
    · exact (div_mul_cancel₀ Z2 hZ1).symm
  · rintro ⟨lam, hlam, rfl, rfl, rfl⟩
    have hinv := jac_scale_aff_invariant X1 Y1 Z1 lam hZ1 hlam
    exact ⟨hinv.1.symm, hinv.2.symm⟩

/-- Jacobian negation `(X, -Y, Z)` preserves the Jacobian curve equation, commutes with
weighted scaling, and projects to affine negation `(X / Z^2, -(Y / Z^3))`. -/
theorem jac_neg_properties {F : Type*} [Field F] (a b X Y Z lam : F)
    (hJ : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    (-Y) ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6 ∧
    lam ^ 3 * (-Y) = -(lam ^ 3 * Y) ∧
    (-Y) / Z ^ 3 = -(Y / Z ^ 3) := by
  refine ⟨?_, by ring, neg_div (Z ^ 3) Y⟩
  simpa [neg_sq] using hJ

/-- Monoid action of weighted scaling: identity `lam = 1` and composition `lam1 * lam2`. -/
theorem jac_scale_action {R : Type*} [CommRing R] (X Y Z lam1 lam2 : R) :
    ((1 : R) ^ 2 * X = X ∧ (1 : R) ^ 3 * Y = Y ∧ (1 : R) * Z = Z) ∧
    (lam2 ^ 2 * (lam1 ^ 2 * X) = (lam2 * lam1) ^ 2 * X ∧
     lam2 ^ 3 * (lam1 ^ 3 * Y) = (lam2 * lam1) ^ 3 * Y ∧
     lam2 * (lam1 * Z) = (lam2 * lam1) * Z) := by
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

/-- Affine-to-Jacobian-to-affine roundtrip for any `Z ≠ 0`. -/
theorem aff_jac_roundtrip {F : Type*} [Field F] (x y Z : F) (hZ : Z ≠ 0) :
    (x * Z ^ 2) / Z ^ 2 = x ∧ (y * Z ^ 3) / Z ^ 3 = y := by
  exact ⟨mul_div_cancel_right₀ x (pow_ne_zero 2 hZ), mul_div_cancel_right₀ y (pow_ne_zero 3 hZ)⟩

/-- Point-at-infinity locus (`Z = 0`): on `Y^2 = X^3 + a*X*Z^4 + b*Z^6`, setting `Z = 0`
reduces to `Y^2 = X^3`; if `X ≠ 0`, setting `t = Y / X` yields `X = t^2` and `Y = t^3`,
showing every finite-nonzero point at `Z = 0` is a weighted scaling of `(1, 1, 0)`. -/
theorem jac_infinity_locus {F : Type*} [Field F] (a b X Y : F)
    (hJ : Y ^ 2 = X ^ 3 + a * X * (0 : F) ^ 4 + b * (0 : F) ^ 6)
    (hX : X ≠ 0) :
    Y ^ 2 = X ^ 3 ∧
    let t := Y / X
    t ≠ 0 ∧ X = t ^ 2 * 1 ∧ Y = t ^ 3 * 1 := by
  have hYX : Y ^ 2 = X ^ 3 := by
    simpa using hJ
  have hY : Y ≠ 0 := by
    intro h0
    rw [h0] at hYX
    exact pow_ne_zero 3 hX (by simpa using hYX.symm)
  dsimp only
  refine ⟨hYX, div_ne_zero hY hX, ?_, ?_⟩
  · rw [mul_one, div_pow, eq_div_iff (pow_ne_zero 2 hX)]
    linear_combination -hYX
  · rw [mul_one, div_pow, eq_div_iff (pow_ne_zero 3 hX)]
    linear_combination -Y * hYX

end ECDLP.R1072
