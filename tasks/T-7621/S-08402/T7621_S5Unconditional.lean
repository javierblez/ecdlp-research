import Mathlib

open Polynomial Matrix WeierstrassCurve
open scoped BigOperators

/-!
# Unconditional Signed-Sum Criterion for Degree-Normalized Semaev S5 Resultant

This standalone Lean 4 + Mathlib formalization proves the unconditional signed-sum
equivalence for the degree-normalized scalar S5 resultant

  `S5evalFixed a b x0 x1 x2 x3 x4 := Polynomial.resultant (S4poly a b x0 x1 x2) (S3poly a b x3 x4) 4 2`

on any short Weierstrass curve `shortCurve F a b : y^2 = x^3 + a*x + b` over any field `F`
with `(2 : F) ≠ 0`, with NO algebraically closed field assumption, NO distinct-coordinate
hypothesis, and NO global discriminant hypothesis (only individual point nonsingularity),
explicitly covering all repeated-coordinate and 2-torsion degeneracies including the
repeated-last-pair case `x3 = x4`.

Pure algebraic/geometric formalization; no algorithmic or sub-sqrt ECDLP claim is made.
-/

namespace S5Unconditional

/-! ## Section 1: Short Weierstrass curve, signed points, and projective linear factors -/

/-- Short Weierstrass curve `y^2 = x^3 + a*x + b` over a commutative ring `R`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Sign selection on an additive group: `true ↦ P`, `false ↦ -P`. -/
def signedPt {G : Type*} [Neg G] (s : Bool) (P : G) : G :=
  if s then P else -P

@[simp] lemma signedPt_true {G : Type*} [Neg G] (P : G) : signedPt true P = P := rfl
@[simp] lemma signedPt_false {G : Type*} [Neg G] (P : G) : signedPt false P = -P := rfl

lemma neg_signedPt {G : Type*} [InvolutiveNeg G] (s : Bool) (P : G) :
    -signedPt s P = signedPt (!s) P := by
  cases s <;> simp [signedPt]

/-- Projective linear factor of an affine Weierstrass point: `1` for the point at infinity,
and `X - C x` for an affine point `(x, y)`. -/
noncomputable def ptFactor {F : Type*} [Field F] {a b : F} :
    Affine.Point (shortCurve F a b) → F[X]
  | .zero => 1
  | .some x _ _ => X - C x

@[simp] lemma ptFactor_zero {F : Type*} [Field F] {a b : F} :
    ptFactor (0 : Affine.Point (shortCurve F a b)) = 1 := rfl

lemma ptFactor_some {F : Type*} [Field F] {a b x y : F}
    (h : Affine.Nonsingular (shortCurve F a b) x y) :
    ptFactor (Affine.Point.some x y h) = X - C x := rfl

lemma ptFactor_neg {F : Type*} [Field F] {a b : F}
    (P : Affine.Point (shortCurve F a b)) :
    ptFactor (-P) = ptFactor P := by
  cases P with
  | zero =>
    change ptFactor (-(0 : Affine.Point (shortCurve F a b))) = ptFactor 0
    rw [Affine.Point.neg_zero]
  | some x y h =>
    rw [Affine.Point.neg_some]
    rfl

lemma ptFactor_natDegree_le {F : Type*} [Field F] {a b : F}
    (P : Affine.Point (shortCurve F a b)) :
    (ptFactor P).natDegree ≤ 1 := by
  cases P with
  | zero => simp [ptFactor]
  | some x y h =>
    rw [ptFactor_some]
    exact (Polynomial.natDegree_X_sub_C x).le

lemma ptFactor_coeff_one_eq_zero_iff {F : Type*} [Field F] {a b : F}
    (P : Affine.Point (shortCurve F a b)) :
    (ptFactor P).coeff 1 = 0 ↔ P = 0 := by
  cases P with
  | zero =>
    change (1 : F[X]).coeff 1 = 0 ↔ (0 : Affine.Point (shortCurve F a b)) = 0
    simp [Polynomial.coeff_one]
  | some x y h =>
    simp only [ptFactor, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      Nat.one_ne_zero, ↓reduceIte, sub_zero, one_ne_zero, false_iff]
    intro h0
    change Affine.Point.some x y h = Affine.Point.zero at h0
    cases h0

/-! ## Section 2: Semaev S3, S4, and degree-normalized S5 definitions -/

/-- Univariate Semaev `S3` polynomial in `z` with parameters `(a, b, x0, x1)`. -/
noncomputable def S3poly {R : Type*} [CommRing R] (a b x0 x1 : R) : R[X] :=
  C ((x0 - x1) ^ 2) * X ^ 2
    - C (2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) * X
    + C ((x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1))

/-- Scalar evaluation of Semaev `S3`. -/
def S3eval {R : Type*} [CommRing R] (a b x0 x1 z : R) : R :=
  (x0 - x1) ^ 2 * z ^ 2
    - 2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b) * z
    + ((x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1))

lemma S3poly_eval {R : Type*} [CommRing R] (a b x0 x1 z : R) :
    (S3poly a b x0 x1).eval z = S3eval a b x0 x1 z := by
  simp [S3poly, S3eval]

lemma S3poly_coeff_zero {R : Type*} [CommRing R] (a b x0 x1 : R) :
    (S3poly a b x0 x1).coeff 0 = (x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1) := by
  unfold S3poly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
  simp [show (0 : ℕ) ≠ 2 by decide]

lemma S3poly_coeff_one {R : Type*} [CommRing R] (a b x0 x1 : R) :
    (S3poly a b x0 x1).coeff 1 = -(2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) := by
  unfold S3poly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C]
  simp [show (1 : ℕ) ≠ 2 by decide]

lemma S3poly_coeff_two {R : Type*} [CommRing R] (a b x0 x1 : R) :
    (S3poly a b x0 x1).coeff 2 = (x0 - x1) ^ 2 := by
  unfold S3poly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp [show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide]

lemma S3poly_natDegree_le {R : Type*} [CommRing R] (a b x0 x1 : R) :
    (S3poly a b x0 x1).natDegree ≤ 2 := by
  unfold S3poly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))
  · exact (Polynomial.natDegree_C _).le.trans (by omega)

/-- Univariate Semaev `S4` polynomial in `x3`, defined as the fixed-degree `(2, 2)`
Sylvester resultant eliminating the intermediate variable between `S3(x0, x1, Z)` and
`S3(x2, X, Z)`. -/
noncomputable def S4poly {R : Type*} [CommRing R] (a b x0 x1 x2 : R) : R[X] :=
  Polynomial.resultant ((S3poly a b x0 x1).map C) (S3poly (C a) (C b) (C x2) X) 2 2

/-- Degree-normalized scalar Semaev `S5` resultant: fixed-degree `(4, 2)` Sylvester
resultant of `S4poly a b x0 x1 x2` and `S3poly a b x3 x4`. -/
noncomputable def S5evalFixed {R : Type*} [CommRing R] (a b x0 x1 x2 x3 x4 : R) : R :=
  Polynomial.resultant (S4poly a b x0 x1 x2) (S3poly a b x3 x4) 4 2

/-- Symmetry of `S3` in the outer variable `X` and substituted value `u`:
evaluating `S3poly (C a) (C b) (C x2) X` at `Z = C u` recovers `S3poly a b u x2`. -/
lemma S3poly_eval_C_swap {R : Type*} [CommRing R] (a b x2 u : R) :
    (S3poly (C a) (C b) (C x2) X).eval (C u) = S3poly a b u x2 := by
  ext n
  simp only [S3poly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hpoly :
      (C x2 - X) ^ 2 * C u ^ 2 -
        C 2 * ((C x2 + X) * (C x2 * X + C a) + C 2 * C b) * C u +
        ((C x2 * X - C a) ^ 2 - C 4 * C b * (C x2 + X)) =
      C ((u - x2) ^ 2) * X ^ 2 -
        C (2 * ((u + x2) * (u * x2 + a) + 2 * b)) * X +
        C ((u * x2 - a) ^ 2 - 4 * b * (u + x2)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [show (2 : R[X]) = C 2 from rfl, show (4 : R[X]) = C 4 from rfl] at *
  rw [hpoly]

/-! ## Section 3: Exact fixed-degree `(2, 2)` and `(4, 2)` Sylvester resultant formulas -/

private lemma natDegree_C_mul_X_sub_C_le {R : Type*} [CommRing R] (α u : R) :
    (C α * (X - C u)).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C u).le.trans (by omega)))

private lemma coeff_mul_add_of_natDegree_le {R : Type*} [CommRing R]
    {p q : R[X]} {d1 d2 : ℕ} (hp : p.natDegree ≤ d1) (hq : q.natDegree ≤ d2) :
    (p * q).coeff (d1 + d2) = p.coeff d1 * q.coeff d2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j)]
  rw [Finset.sum_eq_single d1]
  · simp
  · intro k hk hne
    have hlt : k < d1 ∨ d1 < k := lt_or_gt_of_ne hne
    rcases hlt with h1 | h2
    · have hgt : q.natDegree < d1 + d2 - k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    · have hgt : p.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

private lemma eval_of_natDegree_le_two {R : Type*} [CommRing R]
    (g : R[X]) (hg : g.natDegree ≤ 2) (u : R) :
    g.eval u = g.coeff 0 + g.coeff 1 * u + g.coeff 2 * u ^ 2 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg)]
  simp [Finset.sum_range_succ]

private lemma eval_of_natDegree_le_four {R : Type*} [CommRing R]
    (f : R[X]) (hf : f.natDegree ≤ 4) (v : R) :
    f.eval v = f.coeff 0 + f.coeff 1 * v + f.coeff 2 * v ^ 2 +
      f.coeff 3 * v ^ 3 + f.coeff 4 * v ^ 4 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  simp [Finset.sum_range_succ]

/-- Explicit closed-form expansion of Mathlib's `(2, 2)` Sylvester resultant. -/
lemma resultant_2_2_eq {R : Type*} [CommRing R] (f g : R[X]) :
    Polynomial.resultant f g 2 2 =
      g.coeff 0 * (g.coeff 0 * f.coeff 2 ^ 2 - f.coeff 1 * g.coeff 1 * f.coeff 2 +
        f.coeff 0 * g.coeff 2 * f.coeff 2 + f.coeff 1 ^ 2 * g.coeff 2 -
        2 * f.coeff 0 * g.coeff 2 * f.coeff 2) +
      f.coeff 0 * (g.coeff 1 ^ 2 * f.coeff 2 - g.coeff 0 * g.coeff 2 * f.coeff 2 -
        g.coeff 1 * f.coeff 1 * g.coeff 2 + f.coeff 0 * g.coeff 2 ^ 2) := by
  unfold Polynomial.resultant
  let M : Matrix (Fin 4) (Fin 4) R := Polynomial.sylvester f g 2 2
  have hM : ∀ i j : Fin 4, M i j =
      if (j : ℕ) < 2 then
        if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + 2 then g.coeff ((i : ℕ) - (j : ℕ)) else 0
      else
        if (j : ℕ) - 2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) then f.coeff ((i : ℕ) - ((j : ℕ) - 2)) else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M, Polynomial.sylvester, Fin.addCases]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ,
    hM]
  norm_num
  ring

/-- Fixed-degree `(2, 2)` resultant when `f = C α` (degree drop to `0`). -/
lemma resultant_2_2_C {R : Type*} [CommRing R] (α : R) (g : R[X]) :
    Polynomial.resultant (C α) g 2 2 = α ^ 2 * (g.coeff 2) ^ 2 := by
  rw [resultant_2_2_eq]
  simp [Polynomial.coeff_C]
  ring

/-- Fixed-degree `(2, 2)` resultant when `f = C α * (X - C u1)` (degree drop to `1`). -/
lemma resultant_2_2_linear {R : Type*} [CommRing R] (α u1 : R) (g : R[X])
    (hg : g.natDegree ≤ 2) :
    Polynomial.resultant (C α * (X - C u1)) g 2 2 = α ^ 2 * g.coeff 2 * g.eval u1 := by
  rw [resultant_2_2_eq, eval_of_natDegree_le_two g hg u1]
  have h0 : (C α * (X - C u1)).coeff 0 = -(α * u1) := by simp
  have h1 : (C α * (X - C u1)).coeff 1 = α := by simp
  have h2 : (C α * (X - C u1)).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_X_sub_C_le α u1).trans_lt (by omega))
  rw [h0, h1, h2]
  ring

/-- Fixed-degree `(2, 2)` resultant when `f = C α * ((X - C u1) * (X - C u2))`. -/
lemma resultant_2_2_quad {R : Type*} [CommRing R] (α u1 u2 : R) (g : R[X])
    (hg : g.natDegree ≤ 2) :
    Polynomial.resultant (C α * ((X - C u1) * (X - C u2))) g 2 2 =
      α ^ 2 * g.eval u1 * g.eval u2 := by
  rw [resultant_2_2_eq, eval_of_natDegree_le_two g hg u1, eval_of_natDegree_le_two g hg u2]
  have hpoly : C α * ((X - C u1) * (X - C u2)) =
      C α * X ^ 2 - C (α * (u1 + u2)) * X + C (α * u1 * u2) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  ring

private lemma sylv42_entry {R : Type*} [CommRing R] (f g : R[X]) (i j : Fin 6) :
    Polynomial.sylvester f g 4 2 i j =
      if (j : ℕ) < 4 then
        if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + 2 then g.coeff ((i : ℕ) - (j : ℕ)) else 0
      else
        if (j : ℕ) - 4 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) then f.coeff ((i : ℕ) - ((j : ℕ) - 4)) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Polynomial.sylvester, Fin.addCases]

/-- Fixed-degree `(4, 2)` resultant when `g = C δ` (2-torsion repeated-last-pair case):
`sylvester f (C δ) 4 2` is already upper triangular. -/
lemma resultant_4_2_C {R : Type*} [CommRing R] (f : R[X]) (δ : R) :
    Polynomial.resultant f (C δ) 4 2 = δ ^ 4 * (f.coeff 4) ^ 2 := by
  unfold Polynomial.resultant
  have htri : (Polynomial.sylvester f (C δ) 4 2).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i <;> fin_cases j <;> simp_all [sylv42_entry, Polynomial.coeff_C]
  rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  simp [sylv42_entry, Polynomial.coeff_C]
  ring

private def permLin : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

private lemma sign_permLin : Equiv.Perm.sign permLin = 1 := by
  simp [permLin, Equiv.Perm.sign_swap]

private def ULin {R : Type*} [CommRing R] (v0 : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1
      else if j = 1 then v0
      else if j = 2 then v0 ^ 2
      else if j = 3 then v0 ^ 3
      else if j = 4 then v0 ^ 4
      else 0
    else if i = j then 1 else 0

private lemma det_ULin {R : Type*} [CommRing R] (v0 : R) : (ULin v0).det = 1 := by
  have htri : (ULin v0).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i <;> fin_cases j <;> simp_all [ULin]
  rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  simp [ULin]

/-- Fixed-degree `(4, 2)` resultant when `g = C δ * (X - C v0)` (non-2-torsion
repeated-last-pair case): upper-triangularized via `ULin v0` and the 5-cycle `permLin`. -/
lemma resultant_4_2_linear {R : Type*} [CommRing R] (f : R[X]) (hf : f.natDegree ≤ 4)
    (δ v0 : R) :
    Polynomial.resultant f (C δ * (X - C v0)) 4 2 = δ ^ 4 * f.coeff 4 * f.eval v0 := by
  unfold Polynomial.resultant
  let g : R[X] := C δ * (X - C v0)
  have hg0 : g.coeff 0 = -(δ * v0) := by simp [g]
  have hg1 : g.coeff 1 = δ := by simp [g]
  have hg2 : g.coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_X_sub_C_le δ v0).trans_lt (by omega))
  let M : Matrix (Fin 6) (Fin 6) R := Polynomial.sylvester f g 4 2
  let B : Matrix (Fin 6) (Fin 6) R := ULin v0 * M
  let Q : Matrix (Fin 6) (Fin 6) R := B.submatrix permLin id
  have hQdet : Q.det = M.det := by
    change (B.submatrix permLin id).det = M.det
    rw [Matrix.det_permute, sign_permLin]
    simp [B, Matrix.det_mul, det_ULin]
  have hB_ge1 : ∀ i j : Fin 6, i ≠ 0 → B i j = M i j := by
    intro i j hi
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> first | exact absurd rfl hi | simp [ULin]
  have hB_0 : ∀ j : Fin 6, (j : ℕ) < 4 → B 0 j = 0 := by
    intro j hj
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;> first | (dsimp at hj; omega) |
      (simp [ULin, M, sylv42_entry, hg0, hg1, hg2]; ring)
  have hB_04 : B 0 4 = f.eval v0 := by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six, eval_of_natDegree_le_four f hf v0]
    simp [ULin, M, sylv42_entry]
    ring
  have hp0 : permLin 0 = 1 := by decide
  have hp1 : permLin 1 = 2 := by decide
  have hp2 : permLin 2 = 3 := by decide
  have hp3 : permLin 3 = 4 := by decide
  have hp4 : permLin 4 = 0 := by decide
  have hp5 : permLin 5 = 5 := by decide
  have htri : Q.BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i
    · dsimp at hij; omega
    · fin_cases j <;> first | (dsimp at hij; omega) |
        (change B (permLin 1) _ = 0; rw [hp1, hB_ge1 2 _ (by decide)]; simp [M, sylv42_entry, hg2])
    · fin_cases j <;> first | (dsimp at hij; omega) |
        (change B (permLin 2) _ = 0; rw [hp2, hB_ge1 3 _ (by decide)]; simp [M, sylv42_entry, hg2])
    · fin_cases j <;> first | (dsimp at hij; omega) |
        (change B (permLin 3) _ = 0; rw [hp3, hB_ge1 4 _ (by decide)]; simp [M, sylv42_entry, hg2])
    · change B (permLin 4) j = 0
      rw [hp4]
      exact hB_0 j hij
    · change B (permLin 5) j = 0
      rw [hp5, hB_ge1 5 j (by decide)]
      fin_cases j <;> first | (dsimp at hij; omega) | simp [M, sylv42_entry, hg2]
  rw [← hQdet, Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  have hdiag0 : Q 0 0 = δ := by
    change B (permLin 0) 0 = δ
    rw [hp0, hB_ge1 1 0 (by decide)]; simp [M, sylv42_entry, hg1]
  have hdiag1 : Q 1 1 = δ := by
    change B (permLin 1) 1 = δ
    rw [hp1, hB_ge1 2 1 (by decide)]; simp [M, sylv42_entry, hg1]
  have hdiag2 : Q 2 2 = δ := by
    change B (permLin 2) 2 = δ
    rw [hp2, hB_ge1 3 2 (by decide)]; simp [M, sylv42_entry, hg1]
  have hdiag3 : Q 3 3 = δ := by
    change B (permLin 3) 3 = δ
    rw [hp3, hB_ge1 4 3 (by decide)]; simp [M, sylv42_entry, hg1]
  have hdiag4 : Q 4 4 = f.eval v0 := by
    change B (permLin 4) 4 = f.eval v0
    rw [hp4, hB_04]
  have hdiag5 : Q 5 5 = f.coeff 4 := by
    change B (permLin 5) 5 = f.coeff 4
    rw [hp5, hB_ge1 5 5 (by decide)]; simp [M, sylv42_entry]
  rw [hdiag0, hdiag1, hdiag2, hdiag3, hdiag4, hdiag5]
  ring

private def permQuadRow : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap 2 4 * Equiv.swap 1 3 * Equiv.swap 3 5 * Equiv.swap 4 5

private def permQuadCol : Equiv.Perm (Fin 6) :=
  Equiv.swap (4 : Fin 6) 5

private lemma sign_permQuadRow : Equiv.Perm.sign permQuadRow = -1 := by
  simp [permQuadRow, Equiv.Perm.sign_swap]

private lemma sign_permQuadCol : Equiv.Perm.sign permQuadCol = -1 := by
  simp [permQuadCol, Equiv.Perm.sign_swap]

private def UQuad {R : Type*} [CommRing R] (v0 v1 : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1
      else if j = 1 then v0
      else if j = 2 then v0 ^ 2
      else if j = 3 then v0 ^ 3
      else if j = 4 then v0 ^ 4
      else v0 ^ 5
    else if i = 1 then
      if j = 0 then 0
      else if j = 1 then 1
      else if j = 2 then v0 + v1
      else if j = 3 then v0 ^ 2 + v0 * v1 + v1 ^ 2
      else if j = 4 then v0 ^ 3 + v0 ^ 2 * v1 + v0 * v1 ^ 2 + v1 ^ 3
      else v0 ^ 4 + v0 ^ 3 * v1 + v0 ^ 2 * v1 ^ 2 + v0 * v1 ^ 3 + v1 ^ 4
    else if i = j then 1 else 0

private def VQuad {R : Type*} [CommRing R] (v0 : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if i = 4 ∧ j = 5 then -v0
    else if i = j then 1 else 0

private lemma det_UQuad {R : Type*} [CommRing R] (v0 v1 : R) : (UQuad v0 v1).det = 1 := by
  have htri : (UQuad v0 v1).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i <;> fin_cases j <;> simp_all [UQuad]
  rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  simp [UQuad]

private lemma det_VQuad {R : Type*} [CommRing R] (v0 : R) : (VQuad v0).det = 1 := by
  have htri : (VQuad v0).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i <;> fin_cases j <;> simp_all [VQuad]
  rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  simp [VQuad]

/-- Fixed-degree `(4, 2)` resultant when `g = C δ * (X - C v0) * (X - C v1)`
(generic quadratic case, including `v0 = v1`): upper-triangularized via `UQuad`, `VQuad`,
and the odd row/column permutations `permQuadRow`, `permQuadCol`. -/
lemma resultant_4_2_quad {R : Type*} [CommRing R] (f : R[X]) (hf : f.natDegree ≤ 4)
    (δ v0 v1 : R) :
    Polynomial.resultant f (C δ * (X - C v0) * (X - C v1)) 4 2 =
      δ ^ 4 * f.eval v0 * f.eval v1 := by
  unfold Polynomial.resultant
  let g : R[X] := C δ * (X - C v0) * (X - C v1)
  have hg_eq : g = C δ * X ^ 2 - C (δ * (v0 + v1)) * X + C (δ * v0 * v1) := by
    dsimp only [g]
    simp only [map_add, map_mul]
    ring
  have hg0 : g.coeff 0 = δ * v0 * v1 := by
    rw [hg_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have hg1 : g.coeff 1 = -(δ * (v0 + v1)) := by
    rw [hg_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have hg2 : g.coeff 2 = δ := by
    rw [hg_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  let M : Matrix (Fin 6) (Fin 6) R := Polynomial.sylvester f g 4 2
  let B : Matrix (Fin 6) (Fin 6) R := UQuad v0 v1 * M
  let P : Matrix (Fin 6) (Fin 6) R := B * VQuad v0
  let Q : Matrix (Fin 6) (Fin 6) R := P.submatrix permQuadRow permQuadCol
  have hQdet : Q.det = M.det := by
    have hsub : Q = (P.submatrix id permQuadCol).submatrix permQuadRow id := rfl
    have hcol : (P.submatrix id permQuadCol).det = Equiv.Perm.sign permQuadCol * P.det := by
      rw [← Matrix.det_transpose]
      have ht : (P.submatrix id permQuadCol)ᵀ = Pᵀ.submatrix permQuadCol id := rfl
      rw [ht, Matrix.det_permute, Matrix.det_transpose]
    rw [hsub, Matrix.det_permute, hcol, sign_permQuadRow, sign_permQuadCol]
    simp [P, B, Matrix.det_mul, det_UQuad, det_VQuad]
  have hP_col : ∀ i j : Fin 6, P i j = if j = 5 then B i 5 - v0 * B i 4 else B i j := by
    intro i j
    dsimp only [P]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;> simp [VQuad] <;> ring
  have hB_ge2 : ∀ i j : Fin 6, 2 ≤ (i : ℕ) → B i j = M i j := by
    intro i j hi
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> first | (dsimp at hi; omega) | simp [UQuad]
  have hB_0 : ∀ j : Fin 6, (j : ℕ) < 4 → B 0 j = 0 := by
    intro j hj
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;> first | (dsimp at hj; omega) | (simp [UQuad, M, sylv42_entry, hg0, hg1, hg2]; ring)
  have hB_1 : ∀ j : Fin 6, (j : ℕ) < 4 → B 1 j = 0 := by
    intro j hj
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;> first | (dsimp at hj; omega) | (simp [UQuad, M, sylv42_entry, hg0, hg1, hg2]; ring)
  have hB_04 : B 0 4 = f.eval v0 := by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six, eval_of_natDegree_le_four f hf v0]
    simp [UQuad, M, sylv42_entry]; ring
  have hB_05 : B 0 5 = v0 * f.eval v0 := by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six, eval_of_natDegree_le_four f hf v0]
    simp [UQuad, M, sylv42_entry]; ring
  have hP_05 : P 0 5 = 0 := by
    rw [hP_col]; simp [hB_04, hB_05]
  have hP_15 : P 1 5 = f.eval v1 := by
    rw [hP_col]; simp only [↓reduceIte]
    dsimp only [B]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_six,
      eval_of_natDegree_le_four f hf v1]
    simp [UQuad, M, sylv42_entry]; ring
  have hr0 : permQuadRow 0 = 2 := by decide
  have hr1 : permQuadRow 1 = 3 := by decide
  have hr2 : permQuadRow 2 = 4 := by decide
  have hr3 : permQuadRow 3 = 5 := by decide
  have hr4 : permQuadRow 4 = 1 := by decide
  have hr5 : permQuadRow 5 = 0 := by decide
  have hc0 : permQuadCol 0 = 0 := by decide
  have hc1 : permQuadCol 1 = 1 := by decide
  have hc2 : permQuadCol 2 = 2 := by decide
  have hc3 : permQuadCol 3 = 3 := by decide
  have hc4 : permQuadCol 4 = 5 := by decide
  have hc5 : permQuadCol 5 = 4 := by decide
  have hpc : ∀ j : Fin 6, (j : ℕ) < 4 → permQuadCol j = j := by decide
  have htri : Q.BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i
    · dsimp at hij; omega
    · change P (permQuadRow 1) (permQuadCol j) = 0
      rw [hr1, hpc j (by dsimp at hij; omega), hP_col,
        if_neg (by intro h; subst h; dsimp at hij; omega), hB_ge2 3 j (by decide)]
      have hj0 : j = 0 := Fin.ext (by dsimp at hij; omega)
      subst hj0; simp [M, sylv42_entry]
    · change P (permQuadRow 2) (permQuadCol j) = 0
      rw [hr2, hpc j (by dsimp at hij; omega), hP_col,
        if_neg (by intro h; subst h; dsimp at hij; omega), hB_ge2 4 j (by decide)]
      fin_cases j <;> first | (dsimp at hij; omega) | simp [M, sylv42_entry]
    · change P (permQuadRow 3) (permQuadCol j) = 0
      rw [hr3, hpc j (by dsimp at hij; omega), hP_col,
        if_neg (by intro h; subst h; dsimp at hij; omega), hB_ge2 5 j (by decide)]
      fin_cases j <;> first | (dsimp at hij; omega) | simp [M, sylv42_entry]
    · change P (permQuadRow 4) (permQuadCol j) = 0
      rw [hr4, hpc j hij, hP_col, if_neg (by intro h; subst h; dsimp at hij; omega)]
      exact hB_1 j hij
    · change P (permQuadRow 5) (permQuadCol j) = 0
      by_cases hj4 : (j : ℕ) < 4
      · rw [hr5, hpc j hj4, hP_col, if_neg (by intro h; subst h; omega)]
        exact hB_0 j hj4
      · have hj : j = 4 := Fin.ext (by dsimp at hij; omega)
        subst hj
        rw [hr5, hc4]
        exact hP_05
  rw [← hQdet, Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  have hd0 : Q 0 0 = δ := by
    change P (permQuadRow 0) (permQuadCol 0) = δ
    rw [hr0, hc0, hP_col, if_neg (by decide), hB_ge2 2 0 (by decide)]; simp [M, sylv42_entry, hg2]
  have hd1 : Q 1 1 = δ := by
    change P (permQuadRow 1) (permQuadCol 1) = δ
    rw [hr1, hc1, hP_col, if_neg (by decide), hB_ge2 3 1 (by decide)]; simp [M, sylv42_entry, hg2]
  have hd2 : Q 2 2 = δ := by
    change P (permQuadRow 2) (permQuadCol 2) = δ
    rw [hr2, hc2, hP_col, if_neg (by decide), hB_ge2 4 2 (by decide)]; simp [M, sylv42_entry, hg2]
  have hd3 : Q 3 3 = δ := by
    change P (permQuadRow 3) (permQuadCol 3) = δ
    rw [hr3, hc3, hP_col, if_neg (by decide), hB_ge2 5 3 (by decide)]; simp [M, sylv42_entry, hg2]
  have hd4 : Q 4 4 = f.eval v1 := by
    change P (permQuadRow 4) (permQuadCol 4) = f.eval v1
    rw [hr4, hc4, hP_15]
  have hd5 : Q 5 5 = f.eval v0 := by
    change P (permQuadRow 5) (permQuadCol 5) = f.eval v0
    rw [hr5, hc5, hP_col, if_neg (by decide)]; exact hB_04
  rw [hd0, hd1, hd2, hd3, hd4, hd5]
  ring

/-! ## Section 4: Short Weierstrass curve arithmetic and unconditional S3 / S4 factorizations -/

lemma shortCurve_equation_iff {F : Type*} [Field F] (a b x y : F) :
    (shortCurve F a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp only [shortCurve, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination h

lemma shortCurve_negY {F : Type*} [Field F] (a b x y : F) :
    (shortCurve F a b).toAffine.negY x y = -y := by
  simp [shortCurve, Affine.negY]

lemma shortCurve_nonsingular_two_torsion {F : Type*} [Field F] {a b x0 : F}
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 0) :
    3 * x0 ^ 2 + a ≠ 0 := by
  rw [Affine.nonsingular_iff] at h0
  rcases h0.2 with hx | hy
  · intro hzero
    apply hx
    have ha : a = -(3 * x0 ^ 2) := by linear_combination hzero
    simp only [shortCurve, WeierstrassCurve.toAffine, ha]
    ring
  · exfalso
    apply hy
    simp [shortCurve, WeierstrassCurve.toAffine]

lemma affine_point_eq_or_neg_of_x_eq {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 : F}
    {h1 : Affine.Nonsingular (shortCurve F a b) x1 y1}
    {h2 : Affine.Nonsingular (shortCurve F a b) x2 y2}
    (hx : x1 = x2) :
    Affine.Point.some x1 y1 h1 = Affine.Point.some x2 y2 h2 ∨
      Affine.Point.some x1 y1 h1 = -Affine.Point.some x2 y2 h2 := by
  subst hx
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have heq2 : y2 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y2).mp h2.1
  have hdiff : (y1 - y2) * (y1 + y2) = 0 := by linear_combination heq1 - heq2
  rcases mul_eq_zero.mp hdiff with hminus | hplus
  · left
    have hy : y1 = y2 := sub_eq_zero.mp hminus
    subst hy; rfl
  · right
    have hy : y1 = -y2 := by linear_combination hplus
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [shortCurve, hy]⟩

private lemma S3poly_factor_distinct_x {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 : F}
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (hx : x0 ≠ x1) :
    let W := shortCurve F a b
    let P0 : Affine.Point W := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point W := Affine.Point.some x1 y1 h1
    S3poly a b x0 x1 = C ((x0 - x1) ^ 2) * ptFactor (P0 + P1) * ptFactor (P0 - P1) := by
  intro W P0 P1
  have heq0 : y0 ^ 2 = x0 ^ 3 + a * x0 + b := (shortCurve_equation_iff a b x0 y0).mp h0.1
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have hneg1_ns : Affine.Nonsingular W x1 (-y1) := by
    have hneg := (Affine.nonsingular_neg (W' := W) (x := x1) (y := y1)).mpr h1
    simpa [W, shortCurve] using hneg
  have hnegP1 : -P1 = Affine.Point.some x1 (-y1) hneg1_ns := by
    dsimp only [P1]
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [W, shortCurve]⟩
  have hnot_opp1 : ¬ (x0 = x1 ∧ y0 = Affine.negY W x1 y1) := fun h => hx h.1
  have hnot_opp2 : ¬ (x0 = x1 ∧ y0 = Affine.negY W x1 (-y1)) := fun h => hx h.1
  have hadd : P0 + P1 = Affine.Point.some
      (Affine.addX W x0 x1 (Affine.slope W x0 x1 y0 y1))
      (Affine.addY W x0 x1 y0 (Affine.slope W x0 x1 y0 y1))
      (Affine.nonsingular_add h0 h1 hnot_opp1) :=
    Affine.Point.add_some hnot_opp1
  have hsub : P0 - P1 = Affine.Point.some
      (Affine.addX W x0 x1 (Affine.slope W x0 x1 y0 (-y1)))
      (Affine.addY W x0 x1 y0 (Affine.slope W x0 x1 y0 (-y1)))
      (Affine.nonsingular_add h0 hneg1_ns hnot_opp2) := by
    rw [sub_eq_add_neg, hnegP1]
    exact Affine.Point.add_some hnot_opp2
  rw [hadd, hsub, ptFactor_some, ptFactor_some]
  set xp := Affine.addX W x0 x1 (Affine.slope W x0 x1 y0 y1)
  set xm := Affine.addX W x0 x1 (Affine.slope W x0 x1 y0 (-y1))
  have hdx : x0 - x1 ≠ 0 := sub_ne_zero.mpr hx
  have hxp : xp = ((y0 - y1) / (x0 - x1)) ^ 2 - x0 - x1 := by
    simp [xp, W, shortCurve, Affine.addX, Affine.slope, hx]
  have hxm : xm = ((y0 + y1) / (x0 - x1)) ^ 2 - x0 - x1 := by
    have : y0 - -y1 = y0 + y1 := sub_neg_eq_add y0 y1
    simp [xm, W, shortCurve, Affine.addX, Affine.slope, hx, this]
  have h0' : y0 ^ 4 = (x0 ^ 3 + a * x0 + b) ^ 2 := by
    calc y0 ^ 4 = (y0 ^ 2) ^ 2 := by ring
      _ = (x0 ^ 3 + a * x0 + b) ^ 2 := by rw [heq0]
  have h1' : y1 ^ 4 = (x1 ^ 3 + a * x1 + b) ^ 2 := by
    calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
      _ = (x1 ^ 3 + a * x1 + b) ^ 2 := by rw [heq1]
  have hsum : (x0 - x1) ^ 2 * (xp + xm) = 2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b) := by
    rw [hxp, hxm]
    field_simp [hdx]
    ring_nf
    rw [heq0, heq1]
    ring
  have hprod : (x0 - x1) ^ 2 * (xp * xm) = (x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1) := by
    rw [hxp, hxm]
    field_simp [hdx]
    ring_nf
    rw [h0', h1', heq0, heq1]
    ring
  have hrhs : C ((x0 - x1) ^ 2) * (X - C xp) * (X - C xm) =
      C ((x0 - x1) ^ 2) * X ^ 2 - C ((x0 - x1) ^ 2 * (xp + xm)) * X +
      C ((x0 - x1) ^ 2 * (xp * xm)) := by
    simp only [map_add, map_mul]
    ring
  rw [hrhs, hsum, hprod]
  rfl

private lemma S3poly_factor_double_nonzero_y {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (hy0 : y0 ≠ 0) :
    let W := shortCurve F a b
    let P0 : Affine.Point W := Affine.Point.some x0 y0 h0
    S3poly a b x0 x0 = C (-(4 * y0 ^ 2)) * ptFactor (P0 + P0) := by
  intro W P0
  have heq0 : y0 ^ 2 = x0 ^ 3 + a * x0 + b := (shortCurve_equation_iff a b x0 y0).mp h0.1
  have h2y : 2 * y0 ≠ 0 := mul_ne_zero h2 hy0
  have hnot_opp : ¬ (x0 = x0 ∧ y0 = Affine.negY W x0 y0) := by
    intro h
    rw [shortCurve_negY] at h
    apply h2y
    linear_combination h.2
  have hadd : P0 + P0 = Affine.Point.some
      (Affine.addX W x0 x0 (Affine.slope W x0 x0 y0 y0))
      (Affine.addY W x0 x0 y0 (Affine.slope W x0 x0 y0 y0))
      (Affine.nonsingular_add h0 h0 hnot_opp) :=
    Affine.Point.add_some hnot_opp
  rw [hadd, ptFactor_some]
  set xd := Affine.addX W x0 x0 (Affine.slope W x0 x0 y0 y0)
  have hxd : xd = ((3 * x0 ^ 2 + a) / (2 * y0)) ^ 2 - 2 * x0 := by
    have hneq : y0 ≠ -y0 := by
      intro h; apply h2y; linear_combination h
    simp [xd, W, shortCurve, Affine.addX, Affine.slope, hneq]
    ring
  have hc2 : (x0 - x0) ^ 2 = 0 := by ring
  have hc1 : 2 * ((x0 + x0) * (x0 * x0 + a) + 2 * b) = 4 * y0 ^ 2 := by
    linear_combination -4 * heq0
  have hc0 : (x0 * x0 - a) ^ 2 - 4 * b * (x0 + x0) = (4 * y0 ^ 2) * xd := by
    rw [hxd]
    field_simp [h2, hy0]
    ring_nf
    rw [heq0]
    ring
  unfold S3poly
  rw [hc2, hc1, hc0, map_zero, zero_mul, zero_sub]
  simp only [map_neg, map_mul]
  ring

/-- **Unconditional `S3poly` projective factorization**: for ANY two nonsingular affine points
`P0 = (x0, y0)` and `P1 = (x1, y1)` on `shortCurve F a b` (characteristic `≠ 2`), there exists
a nonzero scalar `α : F` such that `S3poly a b x0 x1 = C α * ptFactor (P0 + P1) * ptFactor (P0 - P1)`.
Covers distinct x-coordinates, non-2-torsion doubling (`P1 = ±P0, y0 ≠ 0`), and 2-torsion (`y0 = 0`). -/
theorem S3poly_factor_unconditional {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1) :
    let P0 : Affine.Point (shortCurve F a b) := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    ∃ α : F, α ≠ 0 ∧ S3poly a b x0 x1 = C α * ptFactor (P0 + P1) * ptFactor (P0 - P1) := by
  intro P0 P1
  by_cases hx : x0 = x1
  · subst hx
    rcases affine_point_eq_or_neg_of_x_eq (h1 := h1) (h2 := h0) rfl with hP1 | hP1
    · have hP1' : P1 = P0 := hP1
      by_cases hy0 : y0 = 0
      · have heq0 : 0 = x0 ^ 3 + a * x0 + b := by
          have := (shortCurve_equation_iff a b x0 y0).mp h0.1
          simpa [hy0] using this
        have h3ne : 3 * x0 ^ 2 + a ≠ 0 := by
          subst hy0
          exact shortCurve_nonsingular_two_torsion h0
        have hnegP0 : -P0 = P0 := by
          dsimp only [P0]
          rw [Affine.Point.neg_some, Affine.Point.some.injEq]
          exact ⟨rfl, by simp [shortCurve, hy0]⟩
        have hsum0 : P0 + P1 = 0 := by
          calc P0 + P1 = -P0 + P0 := by rw [hP1', hnegP0]
            _ = 0 := neg_add_cancel P0
        have hsub0 : P0 - P1 = 0 := by rw [hP1', sub_self]
        refine ⟨(3 * x0 ^ 2 + a) ^ 2, pow_ne_zero 2 h3ne, ?_⟩
        rw [hsum0, hsub0, ptFactor_zero, mul_one, mul_one]
        unfold S3poly
        have h1' : (x0 - x0) ^ 2 = 0 := by ring
        have h2' : 2 * ((x0 + x0) * (x0 * x0 + a) + 2 * b) = 0 := by
          linear_combination -4 * heq0
        have h3' : (x0 * x0 - a) ^ 2 - 4 * b * (x0 + x0) = (3 * x0 ^ 2 + a) ^ 2 := by
          linear_combination 8 * x0 * heq0
        rw [h1', h2', h3']
        simp
      · have h4ne : -(4 * y0 ^ 2) ≠ 0 := by
          have : (2 * y0) ^ 2 = 4 * y0 ^ 2 := by ring
          rw [neg_ne_zero, ← this]
          exact pow_ne_zero 2 (mul_ne_zero h2 hy0)
        refine ⟨-(4 * y0 ^ 2), h4ne, ?_⟩
        rw [hP1', sub_self, ptFactor_zero, mul_one]
        exact S3poly_factor_double_nonzero_y h2 h0 hy0
    · have hP1' : P1 = -P0 := hP1
      by_cases hy0 : y0 = 0
      · have heq0 : 0 = x0 ^ 3 + a * x0 + b := by
          have := (shortCurve_equation_iff a b x0 y0).mp h0.1
          simpa [hy0] using this
        have h3ne : 3 * x0 ^ 2 + a ≠ 0 := by
          subst hy0
          exact shortCurve_nonsingular_two_torsion h0
        have hnegP0 : -P0 = P0 := by
          dsimp only [P0]
          rw [Affine.Point.neg_some, Affine.Point.some.injEq]
          exact ⟨rfl, by simp [shortCurve, hy0]⟩
        have hsum0 : P0 + P1 = 0 := by rw [hP1', add_neg_cancel]
        have hsub0 : P0 - P1 = 0 := by rw [hP1', hnegP0, sub_self]
        refine ⟨(3 * x0 ^ 2 + a) ^ 2, pow_ne_zero 2 h3ne, ?_⟩
        rw [hsum0, hsub0, ptFactor_zero, mul_one, mul_one]
        unfold S3poly
        have h1' : (x0 - x0) ^ 2 = 0 := by ring
        have h2' : 2 * ((x0 + x0) * (x0 * x0 + a) + 2 * b) = 0 := by
          linear_combination -4 * heq0
        have h3' : (x0 * x0 - a) ^ 2 - 4 * b * (x0 + x0) = (3 * x0 ^ 2 + a) ^ 2 := by
          linear_combination 8 * x0 * heq0
        rw [h1', h2', h3']
        simp
      · have h4ne : -(4 * y0 ^ 2) ≠ 0 := by
          have : (2 * y0) ^ 2 = 4 * y0 ^ 2 := by ring
          rw [neg_ne_zero, ← this]
          exact pow_ne_zero 2 (mul_ne_zero h2 hy0)
        refine ⟨-(4 * y0 ^ 2), h4ne, ?_⟩
        rw [hP1', add_neg_cancel, ptFactor_zero, mul_one, sub_neg_eq_add]
        exact S3poly_factor_double_nonzero_y h2 h0 hy0
  · refine ⟨(x0 - x1) ^ 2, pow_ne_zero 2 (sub_ne_zero.mpr hx), ?_⟩
    exact S3poly_factor_distinct_x h0 h1 hx

/-- **Unconditional `S4poly` projective factorization**: for ANY three nonsingular affine points
`P0, P1, P2` on `shortCurve F a b` (characteristic `≠ 2`), there exists a nonzero scalar `γ : F`
such that `S4poly a b x0 x1 x2` factors as
`C γ * ptFactor (P0+P1+P2) * ptFactor (P0+P1-P2) * ptFactor (P0-P1+P2) * ptFactor (P0-P1-P2)`. -/
theorem S4poly_factor_unconditional {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 x2 y2 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2p : Affine.Nonsingular (shortCurve F a b) x2 y2) :
    let P0 : Affine.Point (shortCurve F a b) := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2p
    ∃ γ : F, γ ≠ 0 ∧
      S4poly a b x0 x1 x2 =
        C γ * ptFactor (P0 + P1 + P2) * ptFactor (P0 + P1 - P2) *
          ptFactor (P0 - P1 + P2) * ptFactor (P0 - P1 - P2) := by
  intro P0 P1 P2
  set Q1 := P0 + P1
  set Q2 := P0 - P1
  obtain ⟨α, hα, hS3⟩ := S3poly_factor_unconditional h2 h0 h1
  change S3poly a b x0 x1 = C α * ptFactor Q1 * ptFactor Q2 at hS3
  let g : (F[X])[X] := S3poly (C a) (C b) (C x2) X
  have hg_deg : g.natDegree ≤ 2 := S3poly_natDegree_le (C a) (C b) (C x2) X
  have hg_c2 : g.coeff 2 = (X - C x2) ^ 2 := by
    rw [S3poly_coeff_two]
    ring
  have hS4_def : S4poly a b x0 x1 x2 = Polynomial.resultant ((S3poly a b x0 x1).map C) g 2 2 := rfl
  rw [hS4_def, hS3]
  change ∃ γ : F, γ ≠ 0 ∧
    Polynomial.resultant ((C α * ptFactor Q1 * ptFactor Q2).map C) g 2 2 =
      C γ * ptFactor (Q1 + P2) * ptFactor (Q1 - P2) *
        ptFactor (Q2 + P2) * ptFactor (Q2 - P2)
  cases hQ1 : Q1 with
  | zero =>
    cases hQ2 : Q2 with
    | zero =>
      change ∃ γ : F, γ ≠ 0 ∧
        Polynomial.resultant ((C α * ptFactor (0 : Affine.Point (shortCurve F a b)) *
          ptFactor (0 : Affine.Point (shortCurve F a b))).map C) g 2 2 =
        C γ * ptFactor (0 + P2) * ptFactor (0 - P2) * ptFactor (0 + P2) * ptFactor (0 - P2)
      rw [ptFactor_zero, mul_one, mul_one, Polynomial.map_C, resultant_2_2_C, hg_c2]
      refine ⟨α ^ 2, pow_ne_zero 2 hα, ?_⟩
      simp only [zero_add, zero_sub, ptFactor_neg, P2, ptFactor_some, map_pow]
      ring
    | some u2 v2 hu2 =>
      change ∃ γ : F, γ ≠ 0 ∧
        Polynomial.resultant ((C α * ptFactor (0 : Affine.Point (shortCurve F a b)) *
          ptFactor (Affine.Point.some u2 v2 hu2)).map C) g 2 2 =
        C γ * ptFactor (0 + P2) * ptFactor (0 - P2) *
          ptFactor (Affine.Point.some u2 v2 hu2 + P2) *
          ptFactor (Affine.Point.some u2 v2 hu2 - P2)
      rw [ptFactor_zero, mul_one, ptFactor_some, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        resultant_2_2_linear (C α) (C u2) g hg_deg, hg_c2, S3poly_eval_C_swap]
      obtain ⟨β2, hβ2, hS3_2⟩ := S3poly_factor_unconditional h2 hu2 h2p
      rw [hS3_2]
      refine ⟨α ^ 2 * β2, mul_ne_zero (pow_ne_zero 2 hα) hβ2, ?_⟩
      simp only [zero_add, zero_sub, ptFactor_neg, map_mul, map_pow]
      have hP2f : ptFactor P2 = X - C x2 := ptFactor_some h2p
      rw [hP2f]
      ring
  | some u1 v1 hu1 =>
    cases hQ2 : Q2 with
    | zero =>
      change ∃ γ : F, γ ≠ 0 ∧
        Polynomial.resultant ((C α * ptFactor (Affine.Point.some u1 v1 hu1) *
          ptFactor (0 : Affine.Point (shortCurve F a b))).map C) g 2 2 =
        C γ * ptFactor (Affine.Point.some u1 v1 hu1 + P2) *
          ptFactor (Affine.Point.some u1 v1 hu1 - P2) *
          ptFactor (0 + P2) * ptFactor (0 - P2)
      rw [ptFactor_zero, mul_one, ptFactor_some, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        resultant_2_2_linear (C α) (C u1) g hg_deg, hg_c2, S3poly_eval_C_swap]
      obtain ⟨β1, hβ1, hS3_1⟩ := S3poly_factor_unconditional h2 hu1 h2p
      rw [hS3_1]
      refine ⟨α ^ 2 * β1, mul_ne_zero (pow_ne_zero 2 hα) hβ1, ?_⟩
      simp only [zero_add, zero_sub, ptFactor_neg, map_mul, map_pow]
      have hP2f : ptFactor P2 = X - C x2 := ptFactor_some h2p
      rw [hP2f]
      ring
    | some u2 v2 hu2 =>
      change ∃ γ : F, γ ≠ 0 ∧
        Polynomial.resultant ((C α * ptFactor (Affine.Point.some u1 v1 hu1) *
          ptFactor (Affine.Point.some u2 v2 hu2)).map C) g 2 2 =
        C γ * ptFactor (Affine.Point.some u1 v1 hu1 + P2) *
          ptFactor (Affine.Point.some u1 v1 hu1 - P2) *
          ptFactor (Affine.Point.some u2 v2 hu2 + P2) *
          ptFactor (Affine.Point.some u2 v2 hu2 - P2)
      rw [ptFactor_some, ptFactor_some, mul_assoc, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        resultant_2_2_quad (C α) (C u1) (C u2) g hg_deg, S3poly_eval_C_swap, S3poly_eval_C_swap]
      obtain ⟨β1, hβ1, hS3_1⟩ := S3poly_factor_unconditional h2 hu1 h2p
      obtain ⟨β2, hβ2, hS3_2⟩ := S3poly_factor_unconditional h2 hu2 h2p
      rw [hS3_1, hS3_2]
      refine ⟨α ^ 2 * β1 * β2, mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hβ1) hβ2, ?_⟩
      simp only [map_mul, map_pow]
      ring

/-! ## Section 5: Unconditional signed-sum `iff` criterion for `S5evalFixed` -/

private lemma ptFactor4_natDegree_le {F : Type*} [Field F] {a b : F}
    (γ : F) (A0 A1 A2 A3 : Affine.Point (shortCurve F a b)) :
    (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3).natDegree ≤ 4 := by
  have d0 : (C γ * ptFactor A0).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (ptFactor_natDegree_le A0)
  have d1 : (C γ * ptFactor A0 * ptFactor A1).natDegree ≤ 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d0 (ptFactor_natDegree_le A1))
  have d2 : (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d1 (ptFactor_natDegree_le A2))
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d2 (ptFactor_natDegree_le A3))

private lemma ptFactor4_coeff_four_eq_zero_iff {F : Type*} [Field F] {a b : F}
    {γ : F} (hγ : γ ≠ 0) (A0 A1 A2 A3 : Affine.Point (shortCurve F a b)) :
    (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3).coeff 4 = 0 ↔
      A0 = 0 ∨ A1 = 0 ∨ A2 = 0 ∨ A3 = 0 := by
  have d0 : (C γ * ptFactor A0).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (ptFactor_natDegree_le A0)
  have d1 : (C γ * ptFactor A0 * ptFactor A1).natDegree ≤ 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d0 (ptFactor_natDegree_le A1))
  have d2 : (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d1 (ptFactor_natDegree_le A2))
  have hc4 : (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3).coeff 4 =
      γ * (ptFactor A0).coeff 1 * (ptFactor A1).coeff 1 *
        (ptFactor A2).coeff 1 * (ptFactor A3).coeff 1 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, coeff_mul_add_of_natDegree_le d2 (ptFactor_natDegree_le A3)]
    rw [show (3 : ℕ) = 2 + 1 from rfl, coeff_mul_add_of_natDegree_le d1 (ptFactor_natDegree_le A2)]
    rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_mul_add_of_natDegree_le d0 (ptFactor_natDegree_le A1)]
    simp [Polynomial.coeff_C_mul]
  rw [hc4]
  simp only [mul_eq_zero, hγ, false_or, ptFactor_coeff_one_eq_zero_iff, or_assoc]

private lemma ptFactor_eval_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {a b v w : F} (hv : Affine.Nonsingular (shortCurve F a b) v w)
    (A : Affine.Point (shortCurve F a b)) :
    (ptFactor A).eval v = 0 ↔
      A = Affine.Point.some v w hv ∨ A = -Affine.Point.some v w hv := by
  cases A with
  | zero =>
    simp only [ptFactor, Polynomial.eval_one, one_ne_zero, false_iff, not_or]
    constructor
    · intro h; cases h
    · intro h
      rw [Affine.Point.neg_some] at h
      cases h
  | some u y hu =>
    simp only [ptFactor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero]
    constructor
    · intro huv
      exact affine_point_eq_or_neg_of_x_eq huv.symm
    · rintro (h | h)
      · exact (Affine.Point.some.inj h).1.symm
      · rw [Affine.Point.neg_some] at h
        exact (Affine.Point.some.inj h).1.symm

private lemma ptFactor4_eval_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {a b v w : F} (hv : Affine.Nonsingular (shortCurve F a b) v w)
    {γ : F} (hγ : γ ≠ 0) (A0 A1 A2 A3 : Affine.Point (shortCurve F a b)) :
    (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3).eval v = 0 ↔
      (A0 = Affine.Point.some v w hv ∨ A0 = -Affine.Point.some v w hv) ∨
      (A1 = Affine.Point.some v w hv ∨ A1 = -Affine.Point.some v w hv) ∨
      (A2 = Affine.Point.some v w hv ∨ A2 = -Affine.Point.some v w hv) ∨
      (A3 = Affine.Point.some v w hv ∨ A3 = -Affine.Point.some v w hv) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, hγ, false_or,
    ptFactor_eval_eq_zero_iff hv, or_assoc]

private lemma eq_or_neg_iff_add_signed_eq_zero {G : Type*} [AddCommGroup G]
    (A B : G) :
    (A = B ∨ A = -B) ↔ ∃ s : Bool, A + signedPt s B = 0 := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, by simp⟩
    · exact ⟨true, by simp⟩
  · rintro ⟨s, hs⟩
    cases s
    · left
      simp only [signedPt_false] at hs
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hs)
    · right
      simp only [signedPt_true] at hs
      exact eq_neg_of_add_eq_zero_left hs

private lemma match_B_iff_signed_pair {G : Type*} [AddCommGroup G]
    (A P3 P4 : G) :
    ((A = P3 + P4 ∨ A = -(P3 + P4)) ∨ (A = P3 - P4 ∨ A = -(P3 - P4))) ↔
      ∃ s3 s4 : Bool, A + signedPt s3 P3 + signedPt s4 P4 = 0 := by
  constructor
  · rintro (h | h)
    · obtain ⟨s, hs⟩ := (eq_or_neg_iff_add_signed_eq_zero A (P3 + P4)).mp h
      cases s
      · refine ⟨false, false, ?_⟩
        simp only [signedPt_false] at hs ⊢
        rw [← hs]; abel
      · refine ⟨true, true, ?_⟩
        simp only [signedPt_true] at hs ⊢
        rw [← hs]; abel
    · obtain ⟨s, hs⟩ := (eq_or_neg_iff_add_signed_eq_zero A (P3 - P4)).mp h
      cases s
      · refine ⟨false, true, ?_⟩
        simp only [signedPt_false, signedPt_true] at hs ⊢
        rw [← hs]; abel
      · refine ⟨true, false, ?_⟩
        simp only [signedPt_false, signedPt_true] at hs ⊢
        rw [← hs]; abel
  · rintro ⟨s3, s4, hs⟩
    cases s3 <;> cases s4
    · left; left
      simp only [signedPt_false] at hs
      exact eq_of_sub_eq_zero (by rw [← hs]; abel)
    · right; left
      simp only [signedPt_false, signedPt_true] at hs
      exact eq_of_sub_eq_zero (by rw [← hs]; abel)
    · right; right
      simp only [signedPt_false, signedPt_true] at hs
      exact eq_neg_of_add_eq_zero_left (by rw [← hs]; abel)
    · left; right
      simp only [signedPt_true] at hs
      exact eq_neg_of_add_eq_zero_left (by rw [← hs]; abel)

private lemma match_four_iff_signed_five {G : Type*} [AddCommGroup G]
    (P0 P1 P2 P3 P4 : G) :
    (((P0 + P1 + P2) = (P3 + P4) ∨ (P0 + P1 + P2) = -(P3 + P4)) ∨
     ((P0 + P1 - P2) = (P3 + P4) ∨ (P0 + P1 - P2) = -(P3 + P4)) ∨
     ((P0 - P1 + P2) = (P3 + P4) ∨ (P0 - P1 + P2) = -(P3 + P4)) ∨
     ((P0 - P1 - P2) = (P3 + P4) ∨ (P0 - P1 - P2) = -(P3 + P4))) ∨
    (((P0 + P1 + P2) = (P3 - P4) ∨ (P0 + P1 + P2) = -(P3 - P4)) ∨
     ((P0 + P1 - P2) = (P3 - P4) ∨ (P0 + P1 - P2) = -(P3 - P4)) ∨
     ((P0 - P1 + P2) = (P3 - P4) ∨ (P0 - P1 + P2) = -(P3 - P4)) ∨
     ((P0 - P1 - P2) = (P3 - P4) ∨ (P0 - P1 - P2) = -(P3 - P4))) ↔
      ∃ s0 s1 s2 s3 s4 : Bool,
        signedPt s0 P0 + signedPt s1 P1 + signedPt s2 P2 +
          signedPt s3 P3 + signedPt s4 P4 = 0 := by
  set A0 := P0 + P1 + P2
  set A1 := P0 + P1 - P2
  set A2 := P0 - P1 + P2
  set A3 := P0 - P1 - P2
  set B0 := P3 + P4
  set B1 := P3 - P4
  have hreorg :
      (((A0 = B0 ∨ A0 = -B0) ∨ (A1 = B0 ∨ A1 = -B0) ∨
        (A2 = B0 ∨ A2 = -B0) ∨ (A3 = B0 ∨ A3 = -B0)) ∨
       ((A0 = B1 ∨ A0 = -B1) ∨ (A1 = B1 ∨ A1 = -B1) ∨
        (A2 = B1 ∨ A2 = -B1) ∨ (A3 = B1 ∨ A3 = -B1))) ↔
      (((A0 = B0 ∨ A0 = -B0) ∨ (A0 = B1 ∨ A0 = -B1)) ∨
       ((A1 = B0 ∨ A1 = -B0) ∨ (A1 = B1 ∨ A1 = -B1)) ∨
       ((A2 = B0 ∨ A2 = -B0) ∨ (A2 = B1 ∨ A2 = -B1)) ∨
       ((A3 = B0 ∨ A3 = -B0) ∨ (A3 = B1 ∨ A3 = -B1))) := by tauto
  rw [hreorg, match_B_iff_signed_pair A0 P3 P4, match_B_iff_signed_pair A1 P3 P4,
    match_B_iff_signed_pair A2 P3 P4, match_B_iff_signed_pair A3 P3 P4]
  constructor
  · rintro (⟨s3, s4, h⟩ | ⟨s3, s4, h⟩ | ⟨s3, s4, h⟩ | ⟨s3, s4, h⟩)
    · exact ⟨true, true, true, s3, s4, by simpa [A0, sub_eq_add_neg, add_assoc] using h⟩
    · exact ⟨true, true, false, s3, s4, by simpa [A1, sub_eq_add_neg, add_assoc] using h⟩
    · exact ⟨true, false, true, s3, s4, by simpa [A2, sub_eq_add_neg, add_assoc] using h⟩
    · exact ⟨true, false, false, s3, s4, by simpa [A3, sub_eq_add_neg, add_assoc] using h⟩
  · rintro ⟨s0, s1, s2, s3, s4, h⟩
    have hnorm : ∃ t1 t2 t3 t4 : Bool,
        P0 + signedPt t1 P1 + signedPt t2 P2 + signedPt t3 P3 + signedPt t4 P4 = 0 := by
      cases s0
      · refine ⟨!s1, !s2, !s3, !s4, ?_⟩
        have hneg : -(signedPt false P0 + signedPt s1 P1 + signedPt s2 P2 +
            signedPt s3 P3 + signedPt s4 P4) = 0 := by rw [h, neg_zero]
        simp only [signedPt_false, neg_add, neg_neg, neg_signedPt] at hneg
        exact hneg
      · exact ⟨s1, s2, s3, s4, by simpa using h⟩
    obtain ⟨t1, t2, t3, t4, ht⟩ := hnorm
    cases t1 <;> cases t2
    · right; right; right
      exact ⟨t3, t4, by simpa [A3, sub_eq_add_neg, add_assoc] using ht⟩
    · right; right; left
      exact ⟨t3, t4, by simpa [A2, sub_eq_add_neg, add_assoc] using ht⟩
    · right; left
      exact ⟨t3, t4, by simpa [A1, sub_eq_add_neg, add_assoc] using ht⟩
    · left
      exact ⟨t3, t4, by simpa [A0, sub_eq_add_neg, add_assoc] using ht⟩

/-- **Main Unconditional Theorem**: On any short Weierstrass curve `shortCurve F a b` over any
field `F` with `(2 : F) ≠ 0`, and for ANY five nonsingular affine points `P0, ..., P4` on the
curve (with NO distinct-coordinate hypothesis, NO global discriminant hypothesis, and NO
algebraic closure assumption), the degree-normalized scalar S5 resultant vanishes if and only
if there exist signs `s0, ..., s4 : Bool` with `signedPt s0 P0 + ... + signedPt s4 P4 = 0`. -/
theorem S5evalFixed_eq_zero_iff_signed_sum {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2p : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurve F a b) x4 y4) :
    let P0 : Affine.Point (shortCurve F a b) := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2p
    let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
    let P4 : Affine.Point (shortCurve F a b) := Affine.Point.some x4 y4 h4
    S5evalFixed a b x0 x1 x2 x3 x4 = 0 ↔
      ∃ s0 s1 s2 s3 s4 : Bool,
        signedPt s0 P0 + signedPt s1 P1 + signedPt s2 P2 +
          signedPt s3 P3 + signedPt s4 P4 = 0 := by
  intro P0 P1 P2 P3 P4
  obtain ⟨γ, hγ, hS4⟩ := S4poly_factor_unconditional h2 h0 h1 h2p
  obtain ⟨δ, hδ, hS3⟩ := S3poly_factor_unconditional h2 h3 h4
  set A0 := P0 + P1 + P2
  set A1 := P0 + P1 - P2
  set A2 := P0 - P1 + P2
  set A3 := P0 - P1 - P2
  set B0 := P3 + P4
  set B1 := P3 - P4
  set f : F[X] := C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3
  have hf_deg : f.natDegree ≤ 4 := ptFactor4_natDegree_le γ A0 A1 A2 A3
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ
  rw [← match_four_iff_signed_five P0 P1 P2 P3 P4]
  change Polynomial.resultant (S4poly a b x0 x1 x2) (S3poly a b x3 x4) 4 2 = 0 ↔ _
  rw [hS4, hS3]
  change Polynomial.resultant f (C δ * ptFactor B0 * ptFactor B1) 4 2 = 0 ↔
    (((A0 = B0 ∨ A0 = -B0) ∨ (A1 = B0 ∨ A1 = -B0) ∨
      (A2 = B0 ∨ A2 = -B0) ∨ (A3 = B0 ∨ A3 = -B0)) ∨
     ((A0 = B1 ∨ A0 = -B1) ∨ (A1 = B1 ∨ A1 = -B1) ∨
      (A2 = B1 ∨ A2 = -B1) ∨ (A3 = B1 ∨ A3 = -B1)))
  cases hB0 : B0 with
  | zero =>
    cases hB1 : B1 with
    | zero =>
      simp only [ptFactor]
      rw [mul_one, mul_one, resultant_4_2_C, mul_eq_zero, or_iff_right hδ4, sq_eq_zero_iff,
        ptFactor4_coeff_four_eq_zero_iff hγ A0 A1 A2 A3]
      change _ ↔
        (((A0 = 0 ∨ A0 = -0) ∨ (A1 = 0 ∨ A1 = -0) ∨
          (A2 = 0 ∨ A2 = -0) ∨ (A3 = 0 ∨ A3 = -0)) ∨
         ((A0 = 0 ∨ A0 = -0) ∨ (A1 = 0 ∨ A1 = -0) ∨
          (A2 = 0 ∨ A2 = -0) ∨ (A3 = 0 ∨ A3 = -0)))
      simp [neg_zero]
    | some v1 w1 hv1 =>
      simp only [ptFactor]
      rw [mul_one, resultant_4_2_linear f hf_deg δ v1, mul_assoc, mul_eq_zero, or_iff_right hδ4,
        mul_eq_zero, ptFactor4_coeff_four_eq_zero_iff hγ A0 A1 A2 A3,
        ptFactor4_eval_eq_zero_iff hv1 hγ A0 A1 A2 A3]
      change _ ↔
        (((A0 = 0 ∨ A0 = -0) ∨ (A1 = 0 ∨ A1 = -0) ∨
          (A2 = 0 ∨ A2 = -0) ∨ (A3 = 0 ∨ A3 = -0)) ∨
         ((A0 = Affine.Point.some v1 w1 hv1 ∨ A0 = -Affine.Point.some v1 w1 hv1) ∨
          (A1 = Affine.Point.some v1 w1 hv1 ∨ A1 = -Affine.Point.some v1 w1 hv1) ∨
          (A2 = Affine.Point.some v1 w1 hv1 ∨ A2 = -Affine.Point.some v1 w1 hv1) ∨
          (A3 = Affine.Point.some v1 w1 hv1 ∨ A3 = -Affine.Point.some v1 w1 hv1)))
      simp [neg_zero]
  | some v0 w0 hv0 =>
    cases hB1 : B1 with
    | zero =>
      simp only [ptFactor]
      rw [mul_one, resultant_4_2_linear f hf_deg δ v0, mul_assoc, mul_eq_zero, or_iff_right hδ4,
        mul_eq_zero, ptFactor4_coeff_four_eq_zero_iff hγ A0 A1 A2 A3,
        ptFactor4_eval_eq_zero_iff hv0 hγ A0 A1 A2 A3]
      change _ ↔
        (((A0 = Affine.Point.some v0 w0 hv0 ∨ A0 = -Affine.Point.some v0 w0 hv0) ∨
          (A1 = Affine.Point.some v0 w0 hv0 ∨ A1 = -Affine.Point.some v0 w0 hv0) ∨
          (A2 = Affine.Point.some v0 w0 hv0 ∨ A2 = -Affine.Point.some v0 w0 hv0) ∨
          (A3 = Affine.Point.some v0 w0 hv0 ∨ A3 = -Affine.Point.some v0 w0 hv0)) ∨
         ((A0 = 0 ∨ A0 = -0) ∨ (A1 = 0 ∨ A1 = -0) ∨
          (A2 = 0 ∨ A2 = -0) ∨ (A3 = 0 ∨ A3 = -0)))
      simp only [neg_zero, or_self]
      tauto
    | some v1 w1 hv1 =>
      simp only [ptFactor]
      rw [resultant_4_2_quad f hf_deg δ v0 v1, mul_assoc, mul_eq_zero, or_iff_right hδ4,
        mul_eq_zero, ptFactor4_eval_eq_zero_iff hv0 hγ A0 A1 A2 A3,
        ptFactor4_eval_eq_zero_iff hv1 hγ A0 A1 A2 A3]

/-- **Repeated-last-pair corollary (`x3 = x4`)**: explicitly highlights that `S5evalFixed`
satisfies the unconditional signed-sum criterion when the last two points share the same
x-coordinate (whether `P4 = P3`, `P4 = -P3`, or `2 * P3 = 0`). -/
theorem S5evalFixed_repeated_last_pair_iff {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 x2 y2 x3 y3 y4 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2p : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurve F a b) x3 y4) :
    let P0 : Affine.Point (shortCurve F a b) := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2p
    let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
    let P4 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y4 h4
    S5evalFixed a b x0 x1 x2 x3 x3 = 0 ↔
      ∃ s0 s1 s2 s3 s4 : Bool,
        signedPt s0 P0 + signedPt s1 P1 + signedPt s2 P2 +
          signedPt s3 P3 + signedPt s4 P4 = 0 :=
  S5evalFixed_eq_zero_iff_signed_sum h2 h0 h1 h2p h3 h4

end S5Unconditional
