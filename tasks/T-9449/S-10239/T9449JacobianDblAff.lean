import Mathlib.Tactic

/-!
# T-9449 (`ECDLP.R1072.H3`): Affine-Projection Consistency of Jacobian Doubling

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R1072` (Wave R1072 on `T-0001`):
1. Exact slope relation `slope * (2 * Y * Z) = 3 * X^2 + a * Z^4` (`slope = M / Z3`).
2. Exact reduction contract `ECDLP.R1072.H3` over any `[Field F]` with `(2 : F) ≠ 0`.
3. Explicit division form, unconditional `[CommRing R]` Jacobian doubling closure,
   weighted-scaling equivariance (`lam ↦ lam^2`), negation equivariance `(X3, Y3, -Z3)`,
   2-torsion infinity mapping (`Y = 0 ↦ (M^2, -M^3, 0)`), and NIST P-256 (`a = -3`)
   and secp256k1 (`a = 0`) specializations.
-/

namespace ECDLP.R1072

/-- Intermediate `S = 4 * X * Y^2` in Jacobian doubling. -/
def jacDblS {R : Type*} [CommRing R] (X Y : R) : R :=
  4 * X * Y ^ 2

/-- Intermediate `M = 3 * X^2 + a * Z^4` in Jacobian doubling. -/
def jacDblM {R : Type*} [CommRing R] (a X Z : R) : R :=
  3 * X ^ 2 + a * Z ^ 4

/-- Output `X3 = M^2 - 2 * S` in Jacobian doubling. -/
def jacDblX {R : Type*} [CommRing R] (a X Y Z : R) : R :=
  jacDblM a X Z ^ 2 - 2 * jacDblS X Y

/-- Output `Y3 = M * (S - X3) - 8 * Y^4` in Jacobian doubling. -/
def jacDblY {R : Type*} [CommRing R] (a X Y Z : R) : R :=
  jacDblM a X Z * (jacDblS X Y - jacDblX a X Y Z) - 8 * Y ^ 4

/-- Output `Z3 = 2 * Y * Z` in Jacobian doubling. -/
def jacDblZ {R : Type*} [CommRing R] (Y Z : R) : R :=
  2 * Y * Z

/-- Key slope relation: from `slope * (2 * Y / Z^3) = 3 * (X / Z^2)^2 + a` with `Z ≠ 0`,
we obtain `slope * (2 * Y * Z) = 3 * X^2 + a * Z^4` and (when `2 * Y * Z ≠ 0`) `slope = M / Z3`. -/
theorem jacDbl_slope_mul {F : Type*} [Field F] (a X Y Z slope : F)
    (hZ : Z ≠ 0)
    (hslope : slope * (2 * Y / Z ^ 3) = 3 * (X / Z ^ 2) ^ 2 + a) :
    slope * (2 * Y * Z) = 3 * X ^ 2 + a * Z ^ 4 := by
  have hmul := congrArg (fun t => t * Z ^ 4) hslope
  have hL : slope * (2 * Y / Z ^ 3) * Z ^ 4 = slope * (2 * Y * Z) := by
    field_simp [hZ]
  have hR : (3 * (X / Z ^ 2) ^ 2 + a) * Z ^ 4 = 3 * X ^ 2 + a * Z ^ 4 := by
    field_simp [hZ]
  rw [hL, hR] at hmul
  exact hmul

/-- Exact reduction contract `ECDLP.R1072.H3`: over any `[Field F]` with `(2 : F) ≠ 0`,
given `Y ≠ 0`, `Z ≠ 0`, and `slope * (2 * Y / Z^3) = 3 * (X / Z^2)^2 + a`, the affine
projection `(X3 / Z3^2, Y3 / Z3^3)` of Jacobian doubling coincides identically with
affine tangent-line doubling. -/
theorem H3 {F : Type*} [Field F] (a X Y Z slope : F)
    (h2 : (2 : F) ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hslope : slope * (2 * Y / Z ^ 3) = 3 * (X / Z ^ 2) ^ 2 + a) :
    let S := 4 * X * Y ^ 2
    let M := 3 * X ^ 2 + a * Z ^ 4
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * Y ^ 4
    let Z3 := 2 * Y * Z
    X3 / Z3 ^ 2 = slope ^ 2 - 2 * (X / Z ^ 2) ∧
    Y3 / Z3 ^ 3 = slope * (X / Z ^ 2 - (slope ^ 2 - 2 * (X / Z ^ 2))) - Y / Z ^ 3 := by
  have hM : slope * (2 * Y * Z) = 3 * X ^ 2 + a * Z ^ 4 :=
    jacDbl_slope_mul a X Y Z slope hZ hslope
  have hZ3 : 2 * Y * Z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hY) hZ
  have hslope_eq : slope = (3 * X ^ 2 + a * Z ^ 4) / (2 * Y * Z) := by
    exact eq_div_of_mul_eq hZ3 hM
  dsimp only
  rw [hslope_eq]
  constructor
  · field_simp [h2, hY, hZ]
    ring
  · field_simp [h2, hY, hZ]
    ring

/-- Explicit named-function version of `H3` without an external `slope` variable. -/
theorem jacDbl_aff_explicit {F : Type*} [Field F] (a X Y Z : F)
    (h2 : (2 : F) ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    let lam := (3 * (X / Z ^ 2) ^ 2 + a) / (2 * Y / Z ^ 3)
    jacDblX a X Y Z / jacDblZ Y Z ^ 2 = lam ^ 2 - 2 * (X / Z ^ 2) ∧
    jacDblY a X Y Z / jacDblZ Y Z ^ 3 =
      lam * (X / Z ^ 2 - (lam ^ 2 - 2 * (X / Z ^ 2))) - Y / Z ^ 3 := by
  have hden : 2 * Y / Z ^ 3 ≠ 0 := div_ne_zero (mul_ne_zero h2 hY) (pow_ne_zero 3 hZ)
  have hslope : ((3 * (X / Z ^ 2) ^ 2 + a) / (2 * Y / Z ^ 3)) * (2 * Y / Z ^ 3) =
      3 * (X / Z ^ 2) ^ 2 + a := div_mul_cancel₀ _ hden
  simpa [jacDblX, jacDblY, jacDblZ, jacDblS, jacDblM] using
    H3 a X Y Z ((3 * (X / Z ^ 2) ^ 2 + a) / (2 * Y / Z ^ 3)) h2 hY hZ hslope

/-- Unconditional `[CommRing R]` Jacobian doubling closure: `Y3^2 = X3^3 + a*X3*Z3^4 + b*Z3^6`. -/
theorem jacDbl_curve_closure {R : Type*} [CommRing R] (a b X Y Z : R)
    (hJ : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    jacDblY a X Y Z ^ 2 =
      jacDblX a X Y Z ^ 3 + a * jacDblX a X Y Z * jacDblZ Y Z ^ 4 + b * jacDblZ Y Z ^ 6 := by
  unfold jacDblY jacDblX jacDblZ jacDblS jacDblM
  have hdiff :
      ((3 * X ^ 2 + a * Z ^ 4) * (4 * X * Y ^ 2 - ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2))) - 8 * Y ^ 4) ^ 2 -
      (((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
        a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
        b * (2 * Y * Z) ^ 6) =
      64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6)) := by
    ring
  linear_combination hdiff + 64 * Y ^ 6 * hJ

/-- Weighted-scaling equivariance of Jacobian doubling over any `[CommRing R]`:
scaling `(X, Y, Z)` by `lam` scales `(X3, Y3, Z3)` by `lam^4` (since `Z3 = 2*Y*Z` has
weight `3 + 1 = 4`). -/
theorem jacDbl_scale_equivariant {R : Type*} [CommRing R] (a X Y Z lam : R) :
    jacDblX a (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z) = (lam ^ 4) ^ 2 * jacDblX a X Y Z ∧
    jacDblY a (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z) = (lam ^ 4) ^ 3 * jacDblY a X Y Z ∧
    jacDblZ (lam ^ 3 * Y) (lam * Z) = (lam ^ 4) * jacDblZ Y Z := by
  unfold jacDblY jacDblX jacDblZ jacDblS jacDblM
  refine ⟨by ring, by ring, by ring⟩

/-- Negation equivariance of Jacobian doubling: negating `Y ↦ -Y` keeps `(X3, Y3)` fixed
and negates `Z3 ↦ -Z3`, so the affine projection negates `(x3, y3) ↦ (x3, -y3)`. -/
theorem jacDbl_neg_equivariant {F : Type*} [Field F] (a X Y Z : F) :
    jacDblX a X (-Y) Z = jacDblX a X Y Z ∧
    jacDblY a X (-Y) Z = jacDblY a X Y Z ∧
    jacDblZ (-Y) Z = -jacDblZ Y Z ∧
    jacDblX a X (-Y) Z / jacDblZ (-Y) Z ^ 2 = jacDblX a X Y Z / jacDblZ Y Z ^ 2 ∧
    jacDblY a X (-Y) Z / jacDblZ (-Y) Z ^ 3 = -(jacDblY a X Y Z / jacDblZ Y Z ^ 3) := by
  have hx : jacDblX a X (-Y) Z = jacDblX a X Y Z := by unfold jacDblX jacDblS jacDblM; ring
  have hy : jacDblY a X (-Y) Z = jacDblY a X Y Z := by unfold jacDblY jacDblX jacDblS jacDblM; ring
  have hz : jacDblZ (-Y) Z = -jacDblZ Y Z := by unfold jacDblZ; ring
  refine ⟨hx, hy, hz, ?_, ?_⟩
  · rw [hx, hz, neg_sq]
  · rw [hy, hz]
    have hcub : (-jacDblZ Y Z) ^ 3 = -(jacDblZ Y Z ^ 3) := by ring
    rw [hcub, div_neg]

/-- 2-torsion doubling (`Y = 0`): Jacobian doubling maps `(X, 0, Z)` to the point at
infinity `(M^2, -M^3, 0)` (weighted scaling of `(1, 1, 0)` by `-M`). -/
theorem jacDbl_two_torsion {R : Type*} [CommRing R] (a X Z : R) :
    jacDblX a X 0 Z = (-jacDblM a X Z) ^ 2 ∧
    jacDblY a X 0 Z = (-jacDblM a X Z) ^ 3 ∧
    jacDblZ (0 : R) Z = 0 := by
  unfold jacDblY jacDblX jacDblZ jacDblS jacDblM
  refine ⟨by ring, by ring, by ring⟩

/-- NIST P-256 (`a = -3`) factorization: `M = 3 * (X - Z^2) * (X + Z^2)`. -/
theorem jacDblM_a_neg3 {R : Type*} [CommRing R] (X Z : R) :
    jacDblM (-3) X Z = 3 * (X - Z ^ 2) * (X + Z ^ 2) := by
  unfold jacDblM
  ring

/-- secp256k1 (`a = 0`) specialization: `M = 3 * X^2`. -/
theorem jacDblM_a_zero {R : Type*} [CommRing R] (X Z : R) :
    jacDblM 0 X Z = 3 * X ^ 2 := by
  unfold jacDblM
  ring

end ECDLP.R1072
