import Mathlib

open Polynomial WeierstrassCurve
open scoped BigOperators

/-!
# Sqrt-Velu (BDLS 2020) Semaev-S3 Biquadratic Resultant Identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) proving the algebraic core of Bernstein-De Feo-Leroux-Smith (2020) `sqrt`-Velu
`O(sqrt(l))` isogeny kernel evaluation via Semaev `S_3` biquadratic polynomials:

1. **Semaev `S_3` = BDLS Biquadratic Factorization (`S3_biquadratic_factor`)**:
   Over any field `F`, for any two points `(x1, y1)` and `(x2, y2)` on `y^2 = x^3 + a*x + b`
   with `x1 ≠ x2`,
   `S3eval a b x1 x2 α = (x1 - x2)^2 * (α - addX x1 y1 x2 y2) * (α - addX x1 y1 x2 (-y2))`,
   linked directly to Mathlib's `WeierstrassCurve.Affine.Point` addition (`affine_point_add_x`).
2. **Sqrt-Velu BSGS Double-Product Kernel Identity (`sqrtVelu_double_product`)**:
   Over arbitrary finite index sets `I, J`,
   `∏ i ∈ I, ∏ j ∈ J, S3eval a b (xP i) (xQ j) α =
      (∏ i ∈ I, ∏ j ∈ J, (xP i - xQ j)^2) *
      ∏ i ∈ I, ∏ j ∈ J, ((α - addX (xP i) (yP i) (xQ j) (yQ j)) *
        (α - addX (xP i) (yP i) (xQ j) (-yQ j)))`.
3. **Monic Root-Product Resultant Bridge (`resultant_hPoly_left`)**:
   For `hPoly I x = ∏ i ∈ I, (X - C (x i))` and any `g : R[X]` with `g.natDegree ≤ n`,
   `Polynomial.resultant (hPoly I x) g I.card n = ∏ i ∈ I, g.eval (x i)`.
   In particular, `Polynomial.resultant (hPoly I xP) (hPoly J xQ) I.card J.card =
   ∏ i ∈ I, ∏ j ∈ J, (xP i - xQ j)`.
4. **Complete Sqrt-Velu Resultant Evaluation Identity (`sqrtVelu_resultant_identity`)**:
   For `F_J(α) = ∏ j ∈ J, S3polyZ a b (xQ j) α` (degree `≤ 2 * |J|`),
   `Polynomial.resultant (hPoly I xP) (F_J a b α J xQ) I.card (2 * J.card) =
     (Polynomial.resultant (hPoly I xP) (hPoly J xQ) I.card J.card)^2 *
     ∏ i ∈ I, ∏ j ∈ J, ((α - x(P_i + Q_j)) * (α - x(P_i - Q_j)))`.
   This directly reduces evaluation of `2 * |I| * |J|` kernel factors to a single resultant of
   degrees `|I|` and `2 * |J|` (`O(sqrt(l))` for balanced BSGS index sets `|I|, |J| ≈ sqrt(l)/2`).

Scope: algebraic isogeny-evaluation identity (`O(sqrt(l))` in isogeny degree `l`);
no `o(sqrt(r))` ECDLP complexity claim is made.
-/

namespace ECDLP.SqrtVelu

/-! ## Section 1: Short Weierstrass curve & Semaev `S_3` biquadratic polynomial -/

/-- Short Weierstrass curve `y^2 = x^3 + a*x + b` over a commutative ring `R`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Scalar Semaev `S_3` / BDLS biquadratic polynomial `S_3(x, y, α)`. -/
def S3eval {R : Type*} [CommRing R] (a b x y α : R) : R :=
  (x - y) ^ 2 * α ^ 2
    - 2 * ((x + y) * (x * y + a) + 2 * b) * α
    + ((x * y - a) ^ 2 - 4 * b * (x + y))

/-- `S_3(Z, y, α)` viewed as a quadratic polynomial in `Z` (for resultant against `h_I(Z)`). -/
noncomputable def S3polyZ {R : Type*} [CommRing R] (a b y α : R) : R[X] :=
  C ((y - α) ^ 2) * X ^ 2
    - C (2 * ((y + α) * (y * α + a) + 2 * b)) * X
    + C ((y * α - a) ^ 2 - 4 * b * (y + α))

theorem S3eval_symm_xy {R : Type*} [CommRing R] (a b x y α : R) :
    S3eval a b x y α = S3eval a b y x α := by
  unfold S3eval; ring

theorem S3eval_symm_cycle {R : Type*} [CommRing R] (a b x y α : R) :
    S3eval a b x y α = S3eval a b y α x := by
  unfold S3eval; ring

theorem S3polyZ_eval {R : Type*} [CommRing R] (a b x y α : R) :
    (S3polyZ a b y α).eval x = S3eval a b x y α := by
  simp only [S3polyZ, S3eval, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem S3polyZ_natDegree_le {R : Type*} [CommRing R] (a b y α : R) :
    (S3polyZ a b y α).natDegree ≤ 2 := by
  unfold S3polyZ
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))
  · exact (Polynomial.natDegree_C _).le.trans (by omega)

/-- Affine short-Weierstrass addition x-coordinate `x(P + Q)` for distinct x-coordinates. -/
def addX {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

/-- **BDLS / Semaev `S_3` Biquadratic Factorization Theorem**:
For any two points `(x1, y1)` and `(x2, y2)` on `y^2 = x^3 + a*x + b` with `x1 ≠ x2`,
`S3eval a b x1 x2 α = (x1 - x2)^2 * (α - addX x1 y1 x2 y2) * (α - addX x1 y1 x2 (-y2))`. -/
theorem S3_biquadratic_factor {F : Type*} [Field F]
    (a b x1 y1 x2 y2 α : F)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x1 ≠ x2) :
    S3eval a b x1 x2 α =
      (x1 - x2) ^ 2 * (α - addX x1 y1 x2 y2) * (α - addX x1 y1 x2 (-y2)) := by
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold S3eval addX
  field_simp [hdx]
  have h1' : y1 ^ 4 = (x1 ^ 3 + a * x1 + b) ^ 2 := by
    calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
      _ = (x1 ^ 3 + a * x1 + b) ^ 2 := by rw [h1]
  have h2' : y2 ^ 4 = (x2 ^ 3 + a * x2 + b) ^ 2 := by
    calc y2 ^ 4 = (y2 ^ 2) ^ 2 := by ring
      _ = (x2 ^ 3 + a * x2 + b) ^ 2 := by rw [h2]
  ring_nf
  rw [h1', h2', h1, h2]
  ring

/-- Link between `addX` and Mathlib's `WeierstrassCurve.Affine.Point` addition for distinct x. -/
theorem affine_point_add_x {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2 : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (hne : x1 ≠ x2) :
    ∃ (y3 : F) (h3 : Affine.Nonsingular (shortCurve F a b) (addX x1 y1 x2 y2) y3),
      Affine.Point.some x1 y1 h1 + Affine.Point.some x2 y2 h2 =
        Affine.Point.some (addX x1 y1 x2 y2) y3 h3 := by
  have hdx1 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have hdx2 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hslope : (shortCurve F a b).toAffine.slope x1 x2 y1 y2 = (y2 - y1) / (x2 - x1) := by
    rw [Affine.slope_of_X_ne hne]
    field_simp [hdx1, hdx2]
    ring
  have hx : (shortCurve F a b).toAffine.addX x1 x2
      ((shortCurve F a b).toAffine.slope x1 x2 y1 y2) = addX x1 y1 x2 y2 := by
    rw [hslope]
    simp [shortCurve, addX, Affine.addX]
  rw [Affine.Point.add_of_X_ne hne]
  simp only [hx]
  generalize_proofs h3'
  exact ⟨_, h3', rfl⟩

/-! ## Section 2: Sqrt-Velu BSGS Double-Product Kernel Factorization -/

/-- **Sqrt-Velu BSGS Double-Product Kernel Identity**:
Over any finite index sets `I, J` and curve points `(xP i, yP i)`, `(xQ j, yQ j)`
on `y^2 = x^3 + a*x + b` with pairwise distinct x-coordinates `xP i ≠ xQ j`,
the double product of Semaev `S_3` biquadratics factors into the cross-difference square
times the `2 * |I| * |J|` affine kernel factors `(α - x(P_i + Q_j)) (α - x(P_i - Q_j))`. -/
theorem sqrtVelu_double_product {F : Type*} [Field F] {ι κ : Type*}
    (a b α : F) (I : Finset ι) (J : Finset κ)
    (xP yP : ι → F) (xQ yQ : κ → F)
    (hP : ∀ i ∈ I, (yP i) ^ 2 = (xP i) ^ 3 + a * xP i + b)
    (hQ : ∀ j ∈ J, (yQ j) ^ 2 = (xQ j) ^ 3 + a * xQ j + b)
    (hne : ∀ i ∈ I, ∀ j ∈ J, xP i ≠ xQ j) :
    (∏ i ∈ I, ∏ j ∈ J, S3eval a b (xP i) (xQ j) α) =
      (∏ i ∈ I, ∏ j ∈ J, (xP i - xQ j) ^ 2) *
      (∏ i ∈ I, ∏ j ∈ J, ((α - addX (xP i) (yP i) (xQ j) (yQ j)) *
        (α - addX (xP i) (yP i) (xQ j) (-yQ j)))) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [S3_biquadratic_factor a b (xP i) (yP i) (xQ j) (yQ j) α (hP i hi) (hQ j hj) (hne i hi j hj)]
  ring

/-! ## Section 3: Monic Root-Product Resultant Bridge (`h_I(Z)` vs `F_J(α, Z)`) -/

/-- Monic polynomial `h_I(Z) = ∏ i ∈ I, (Z - C (x i))` associated to the baby-step set `I`. -/
noncomputable def hPoly {R : Type*} [CommRing R] {ι : Type*} (I : Finset ι) (x : ι → R) : R[X] :=
  ∏ i ∈ I, (X - C (x i))

theorem hPoly_monic {R : Type*} [CommRing R] {ι : Type*} (I : Finset ι) (x : ι → R) :
    (hPoly I x).Monic :=
  Polynomial.monic_prod_of_monic I (fun i => X - C (x i)) (fun i _ => Polynomial.monic_X_sub_C (x i))

theorem hPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (I : Finset ι) (x : ι → R) :
    (hPoly I x).natDegree = I.card := by
  classical
  induction I using Finset.induction with
  | empty => simp [hPoly]
  | @insert a s ha ih =>
    rw [hPoly, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    change ((X - C (x a)) * hPoly s x).natDegree = s.card + 1
    have hm1 : (X - C (x a)).Monic := Polynomial.monic_X_sub_C (x a)
    have hm2 : (hPoly s x).Monic := hPoly_monic s x
    rw [hm1.natDegree_mul' hm2.ne_zero, Polynomial.natDegree_X_sub_C, ih]
    omega

theorem hPoly_eval {R : Type*} [CommRing R] {ι : Type*} (I : Finset ι) (x : ι → R) (z : R) :
    (hPoly I x).eval z = ∏ i ∈ I, (z - x i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [hPoly]
  | @insert a s ha ih =>
    rw [hPoly, Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact congrArg ((z - x a) * ·) ih

/-- **Monic Root-Product Resultant Theorem**:
For any finite index set `I`, points `x : ι → R`, and polynomial `g : R[X]` with `g.natDegree ≤ n`,
the fixed-degree `(|I|, n)` Sylvester resultant `Polynomial.resultant (hPoly I x) g I.card n`
equals the exact evaluation product `∏ i ∈ I, g.eval (x i)`. -/
theorem resultant_hPoly_left {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (I : Finset ι) (x : ι → R) (g : R[X]) (n : ℕ) (hg : g.natDegree ≤ n) :
    Polynomial.resultant (hPoly I x) g I.card n = ∏ i ∈ I, g.eval (x i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp [hPoly]
  | @insert a s ha ih =>
    rw [hPoly, Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      add_comm s.card 1]
    change Polynomial.resultant ((X - C (x a)) * hPoly s x) g (1 + s.card) n = _
    have h1 : (X - C (x a)).natDegree = 1 := Polynomial.natDegree_X_sub_C (x a)
    have hs : (hPoly s x).natDegree = s.card := hPoly_natDegree s x
    have hmul := Polynomial.resultant_mul_left (X - C (x a)) (hPoly s x) g n hg
    rw [h1, hs] at hmul
    rw [hmul, Polynomial.resultant_X_sub_C_left g n (x a) hg, ih]

/-- Specialization: the resultant of two monic root polynomials `hPoly I xP` and `hPoly J xQ`
equals the exact cross-difference product `∏ i ∈ I, ∏ j ∈ J, (xP i - xQ j)`. -/
theorem resultant_hPoly_hPoly {R : Type*} [CommRing R] [Nontrivial R] {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (xP : ι → R) (xQ : κ → R) :
    Polynomial.resultant (hPoly I xP) (hPoly J xQ) I.card J.card =
      ∏ i ∈ I, ∏ j ∈ J, (xP i - xQ j) := by
  rw [resultant_hPoly_left I xP (hPoly J xQ) J.card (hPoly_natDegree J xQ).le]
  refine Finset.prod_congr rfl fun i _ => hPoly_eval J xQ (xP i)

/-! ## Section 4: Complete Sqrt-Velu Resultant Kernel-Evaluation Identity -/

/-- Giant-step biquadratic polynomial `F_J(α, Z) = ∏ j ∈ J, S_3(Z, xQ j, α)` of degree `≤ 2 * |J|`. -/
noncomputable def FJPoly {R : Type*} [CommRing R] {κ : Type*}
    (a b α : R) (J : Finset κ) (xQ : κ → R) : R[X] :=
  ∏ j ∈ J, S3polyZ a b (xQ j) α

theorem FJPoly_natDegree_le {R : Type*} [CommRing R] {κ : Type*}
    (a b α : R) (J : Finset κ) (xQ : κ → R) :
    (FJPoly a b α J xQ).natDegree ≤ 2 * J.card := by
  classical
  induction J using Finset.induction with
  | empty => simp [FJPoly]
  | @insert j s hj ih =>
    rw [FJPoly, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    change (S3polyZ a b (xQ j) α * FJPoly a b α s xQ).natDegree ≤ 2 * (s.card + 1)
    have h1 : (S3polyZ a b (xQ j) α).natDegree ≤ 2 := S3polyZ_natDegree_le a b (xQ j) α
    have hle := Polynomial.natDegree_mul_le (p := S3polyZ a b (xQ j) α) (q := FJPoly a b α s xQ)
    omega

theorem FJPoly_eval {R : Type*} [CommRing R] {κ : Type*}
    (a b α : R) (J : Finset κ) (xQ : κ → R) (z : R) :
    (FJPoly a b α J xQ).eval z = ∏ j ∈ J, S3eval a b z (xQ j) α := by
  classical
  induction J using Finset.induction with
  | empty => simp [FJPoly]
  | @insert j s hj ih =>
    rw [FJPoly, Finset.prod_insert hj, Finset.prod_insert hj, Polynomial.eval_mul, S3polyZ_eval]
    exact congrArg (S3eval a b z (xQ j) α * ·) ih

/-- **Complete Sqrt-Velu (BDLS 2020) Resultant Evaluation Identity**:
The single fixed-degree `(|I|, 2*|J|)` Sylvester resultant of `h_I(Z)` and `F_J(α, Z)` equals
`(Res(h_I, h_J))^2` (an `α`-independent normalization constant) times the `2 * |I| * |J|`
isogeny kernel polynomial factors `(α - x(P_i + Q_j)) (α - x(P_i - Q_j))`. -/
theorem sqrtVelu_resultant_identity {F : Type*} [Field F] {ι κ : Type*}
    (a b α : F) (I : Finset ι) (J : Finset κ)
    (xP yP : ι → F) (xQ yQ : κ → F)
    (hP : ∀ i ∈ I, (yP i) ^ 2 = (xP i) ^ 3 + a * xP i + b)
    (hQ : ∀ j ∈ J, (yQ j) ^ 2 = (xQ j) ^ 3 + a * xQ j + b)
    (hne : ∀ i ∈ I, ∀ j ∈ J, xP i ≠ xQ j) :
    Polynomial.resultant (hPoly I xP) (FJPoly a b α J xQ) I.card (2 * J.card) =
      (Polynomial.resultant (hPoly I xP) (hPoly J xQ) I.card J.card) ^ 2 *
      (∏ i ∈ I, ∏ j ∈ J, ((α - addX (xP i) (yP i) (xQ j) (yQ j)) *
        (α - addX (xP i) (yP i) (xQ j) (-yQ j)))) := by
  rw [resultant_hPoly_left I xP (FJPoly a b α J xQ) (2 * J.card) (FJPoly_natDegree_le a b α J xQ)]
  have heval : (∏ i ∈ I, (FJPoly a b α J xQ).eval (xP i)) =
      ∏ i ∈ I, ∏ j ∈ J, S3eval a b (xP i) (xQ j) α :=
    Finset.prod_congr rfl fun i _ => FJPoly_eval a b α J xQ (xP i)
  rw [heval, sqrtVelu_double_product a b α I J xP yP xQ yQ hP hQ hne, resultant_hPoly_hPoly]
  congr 1
  simp only [Finset.prod_pow]

/-- Non-vanishing of the `α`-independent normalization factor `Res(h_I, h_J)^2` whenever
`xP i ≠ xQ j` for all `i ∈ I, j ∈ J`, enabling exact division to recover the kernel product. -/
theorem sqrtVelu_norm_ne_zero {F : Type*} [Field F] {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (xP : ι → F) (xQ : κ → F)
    (hne : ∀ i ∈ I, ∀ j ∈ J, xP i ≠ xQ j) :
    (Polynomial.resultant (hPoly I xP) (hPoly J xQ) I.card J.card) ^ 2 ≠ 0 := by
  rw [resultant_hPoly_hPoly]
  refine pow_ne_zero 2 ?_
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr (hne i hi j hj)

/-- Exact rational evaluation form of `sqrt`-Velu: dividing `Res(h_I, F_J(α))` by `Res(h_I, h_J)^2`
recovers the exact product of `2 * |I| * |J|` kernel factors `(α - x(P_i ± Q_j))`. -/
theorem sqrtVelu_kernel_quotient {F : Type*} [Field F] {ι κ : Type*}
    (a b α : F) (I : Finset ι) (J : Finset κ)
    (xP yP : ι → F) (xQ yQ : κ → F)
    (hP : ∀ i ∈ I, (yP i) ^ 2 = (xP i) ^ 3 + a * xP i + b)
    (hQ : ∀ j ∈ J, (yQ j) ^ 2 = (xQ j) ^ 3 + a * xQ j + b)
    (hne : ∀ i ∈ I, ∀ j ∈ J, xP i ≠ xQ j) :
    (∏ i ∈ I, ∏ j ∈ J, ((α - addX (xP i) (yP i) (xQ j) (yQ j)) *
        (α - addX (xP i) (yP i) (xQ j) (-yQ j)))) =
      Polynomial.resultant (hPoly I xP) (FJPoly a b α J xQ) I.card (2 * J.card) /
        (Polynomial.resultant (hPoly I xP) (hPoly J xQ) I.card J.card) ^ 2 := by
  have hnz := sqrtVelu_norm_ne_zero I J xP xQ hne
  rw [sqrtVelu_resultant_identity a b α I J xP yP xQ yQ hP hQ hne,
    mul_div_cancel_left₀ _ hnz]

end ECDLP.SqrtVelu
