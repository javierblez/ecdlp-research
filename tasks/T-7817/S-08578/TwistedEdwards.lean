import Mathlib

/-!
# T-7817: Complete Twisted Edwards Curve `AddCommGroup` Law and Explicit Group Isomorphism to Mathlib `WeierstrassCurve.Affine.Point`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) over any field `F` with `(2 : F) ≠ 0`:

1. **Affine twisted Edwards curve & BBJLP completeness theorem**:
   - `EdwardsPoint a d`: affine points `(x, y)` satisfying `a x² + y² = 1 + d x² y²`.
   - `edwards_complete`: whenever `IsSquare a` and `¬ IsSquare d`, BOTH denominators
     `1 + d x₁ x₂ y₁ y₂ ≠ 0` and `1 - d x₁ x₂ y₁ y₂ ≠ 0` for EVERY pair of affine points.
2. **Unified twisted Edwards addition law & closure**:
   - `edZero`, `edNeg`, `edAdd`: unified formulas
     `((x₁ y₂ + y₁ x₂)/(1 + ε), (y₁ y₂ - a x₁ x₂)/(1 - ε))` with `ε = d x₁ x₂ y₁ y₂`.
   - `edAdd_closure_poly`: exact Bernstein-Lange polynomial closure identity.
3. **Explicit bijection & homomorphism to Mathlib `WeierstrassCurve.Affine.Point`**:
   - `edWeierCurve a d`: `Y² = X³ + 2(a + d) X² + (a - d)² X`, proved nonsingular with
     exact discriminant `Δ = 256 a d (a - d)⁴ ≠ 0`.
   - `weier_y_ne_zero_of_x_ne_zero` & `weier_x_add_sub_ne_zero`: under `IsSquare a` and
     `¬ IsSquare d`, every affine point `(X, Y)` on `edWeierCurve a d` with `X ≠ 0`
     automatically satisfies `Y ≠ 0` and `X + (a - d) ≠ 0`.
   - `edToWeier`, `weierToEd`: total mutual inverses `(0, 1) ↔ 0`, `(0, -1) ↔ (0, 0)`,
     `(x, y) ↔ ((a - d)(1 + y)/(1 - y), 2(a - d)(1 + y)/((1 - y) x))`.
   - `edToWeier_add`: full homomorphism proof `edToWeier (edAdd P Q) = edToWeier P + edToWeier Q`.
4. **Full `AddCommGroup` instance & explicit `AddEquiv`**:
   - `CompleteEdwards`: bundled complete twisted Edwards curve equipped with a full
     `AddCommGroup` instance (using the unified Edwards addition law) and an explicit
     `AddEquiv` group isomorphism `edToWeierAddEquiv : CompleteEdwards F h2 a d ha hsq hnsq ≃+ (edWeierCurve a d).Point`.
-/

open WeierstrassCurve
open WeierstrassCurve.Affine (Point)

namespace TwistedEdwards

section CompletenessAndLaw

variable {F : Type*} [Field F]

/-- Affine points `(x, y)` on the twisted Edwards curve `a x² + y² = 1 + d x² y²`. -/
structure EdwardsPoint (a d : F) where
  x : F
  y : F
  eq : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

lemma EdwardsPoint.ext {a d : F} {P Q : EdwardsPoint a d} (hx : P.x = Q.x) (hy : P.y = Q.y) :
    P = Q := by
  cases P; cases Q; simp only at hx hy; subst hx; subst hy; rfl

lemma d_ne_zero_of_not_isSquare {d : F} (hnsq : ¬ IsSquare d) : d ≠ 0 := by
  intro h0
  apply hnsq
  rw [h0]
  exact ⟨0, by simp⟩

lemma a_ne_d_of_sq_not_sq {a d : F} (hsq : IsSquare a) (hnsq : ¬ IsSquare d) : a ≠ d := by
  intro h
  rw [h] at hsq
  exact hnsq hsq

/-- Part (1): BBJLP Completeness Theorem for twisted Edwards curves:
under `(2 : F) ≠ 0`, `IsSquare a`, and `¬ IsSquare d`, for EVERY pair of affine points
`P, Q : EdwardsPoint a d`, both denominators `1 + d x₁ x₂ y₁ y₂ ≠ 0` and
`1 - d x₁ x₂ y₁ y₂ ≠ 0` (zero exceptional pairs). -/
theorem edwards_complete {a d : F} (h2 : (2 : F) ≠ 0) (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (P Q : EdwardsPoint a d) :
    1 + d * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  rcases hsq with ⟨s, hs⟩
  have hs2 : s ^ 2 = a := by linear_combination -hs
  set x1 := P.x
  set y1 := P.y
  set x2 := Q.x
  set y2 := Q.y
  set eps := d * x1 * x2 * y1 * y2
  have hsq_ne : eps ^ 2 ≠ 1 := by
    intro heps2
    have heps0 : eps ≠ 0 := by
      intro h0; rw [h0] at heps2; exact one_ne_zero (by linear_combination -heps2)
    have hx1 : x1 ≠ 0 := fun h => heps0 (by simp [eps, h])
    have hy1 : y1 ≠ 0 := fun h => heps0 (by simp [eps, h])
    have hy2 : y2 ≠ 0 := fun h => heps0 (by simp [eps, h])
    have hsum_eq : a * x1 ^ 2 + y1 ^ 2 = d * x1 ^ 2 * y1 ^ 2 * (a * x2 ^ 2 + y2 ^ 2) := by
      have h1 := P.eq
      have h2' := Q.eq
      calc
        a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2 := h1
        _ = eps ^ 2 + d * x1 ^ 2 * y1 ^ 2 := by rw [heps2]
        _ = d * x1 ^ 2 * y1 ^ 2 * (1 + d * x2 ^ 2 * y2 ^ 2) := by
            simp only [eps]; ring
        _ = d * x1 ^ 2 * y1 ^ 2 * (a * x2 ^ 2 + y2 ^ 2) := by rw [← h2']
    have hnotboth : s * x2 + y2 ≠ 0 ∨ s * x2 - y2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h2y2 : 2 * y2 = 0 := by linear_combination hboth.1 - hboth.2
      exact hy2 ((mul_eq_zero.mp h2y2).resolve_left h2)
    have heps_cases : eps = 1 ∨ eps = -1 := sq_eq_one_iff.mp heps2
    rcases heps_cases with heps1 | hepsm1
    · rcases hnotboth with hp | hm
      · have hden : x1 * y1 * (s * x2 + y2) ≠ 0 := mul_ne_zero (mul_ne_zero hx1 hy1) hp
        have hrel : (s * x1 + y1) ^ 2 = d * (x1 * y1 * (s * x2 + y2)) ^ 2 := by
          have he : d * x1 * x2 * y1 * y2 = 1 := heps1
          linear_combination (x1 ^ 2 - d * x1 ^ 2 * y1 ^ 2 * x2 ^ 2) * hs2 +
            hsum_eq - 2 * s * x1 * y1 * he
        apply hnsq
        refine ⟨(s * x1 + y1) / (x1 * y1 * (s * x2 + y2)), ?_⟩
        field_simp [hden]
        linear_combination -hrel
      · have hden : x1 * y1 * (s * x2 - y2) ≠ 0 := mul_ne_zero (mul_ne_zero hx1 hy1) hm
        have hrel : (s * x1 - y1) ^ 2 = d * (x1 * y1 * (s * x2 - y2)) ^ 2 := by
          have he : d * x1 * x2 * y1 * y2 = 1 := heps1
          linear_combination (x1 ^ 2 - d * x1 ^ 2 * y1 ^ 2 * x2 ^ 2) * hs2 +
            hsum_eq + 2 * s * x1 * y1 * he
        apply hnsq
        refine ⟨(s * x1 - y1) / (x1 * y1 * (s * x2 - y2)), ?_⟩
        field_simp [hden]
        linear_combination -hrel
    · rcases hnotboth with hp | hm
      · have hden : x1 * y1 * (s * x2 + y2) ≠ 0 := mul_ne_zero (mul_ne_zero hx1 hy1) hp
        have hrel : (s * x1 - y1) ^ 2 = d * (x1 * y1 * (s * x2 + y2)) ^ 2 := by
          have he : d * x1 * x2 * y1 * y2 = -1 := hepsm1
          linear_combination (x1 ^ 2 - d * x1 ^ 2 * y1 ^ 2 * x2 ^ 2) * hs2 +
            hsum_eq - 2 * s * x1 * y1 * he
        apply hnsq
        refine ⟨(s * x1 - y1) / (x1 * y1 * (s * x2 + y2)), ?_⟩
        field_simp [hden]
        linear_combination -hrel
      · have hden : x1 * y1 * (s * x2 - y2) ≠ 0 := mul_ne_zero (mul_ne_zero hx1 hy1) hm
        have hrel : (s * x1 + y1) ^ 2 = d * (x1 * y1 * (s * x2 - y2)) ^ 2 := by
          have he : d * x1 * x2 * y1 * y2 = -1 := hepsm1
          linear_combination (x1 ^ 2 - d * x1 ^ 2 * y1 ^ 2 * x2 ^ 2) * hs2 +
            hsum_eq + 2 * s * x1 * y1 * he
        apply hnsq
        refine ⟨(s * x1 + y1) / (x1 * y1 * (s * x2 - y2)), ?_⟩
        field_simp [hden]
        linear_combination -hrel
  constructor
  · intro hc
    exact hsq_ne (by linear_combination (eps - 1) * hc)
  · intro hc
    exact hsq_ne (by linear_combination -(eps + 1) * hc)

/-- Exact Bernstein-Lange polynomial closure identity for twisted Edwards addition. -/
lemma edAdd_closure_poly {a d x1 y1 x2 y2 : F}
    (heq1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (heq2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 =
      (1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 := by
  set eps := d * x1 * x2 * y1 * y2
  set Nx := x1 * y2 + y1 * x2
  set Ny := y1 * y2 - a * x1 * x2
  set U1 := a * x1 ^ 2 + y1 ^ 2
  set V1 := 1 + d * x1 ^ 2 * y1 ^ 2
  set U2 := a * x2 ^ 2 + y2 ^ 2
  set V2 := 1 + d * x2 ^ 2 * y2 ^ 2
  have hpoly : a * Nx ^ 2 * (1 - eps) ^ 2 + Ny ^ 2 * (1 + eps) ^ 2 -
      ((1 + eps) ^ 2 * (1 - eps) ^ 2 + d * Nx ^ 2 * Ny ^ 2) =
      (1 + eps ^ 2) * (U1 * U2 - V1 * V2) -
        d * x1 ^ 2 * y1 ^ 2 * (U2 ^ 2 - V2 ^ 2) -
        d * x2 ^ 2 * y2 ^ 2 * (U1 ^ 2 - V1 ^ 2) := by
    simp only [eps, Nx, Ny, U1, V1, U2, V2]
    ring
  have h0 : (1 + eps ^ 2) * (U1 * U2 - V1 * V2) -
      d * x1 ^ 2 * y1 ^ 2 * (U2 ^ 2 - V2 ^ 2) -
      d * x2 ^ 2 * y2 ^ 2 * (U1 ^ 2 - V1 ^ 2) = 0 := by
    have h1 : U1 = V1 := heq1
    have h2 : U2 = V2 := heq2
    rw [h1, h2]
    ring
  linear_combination hpoly + h0

/-- Neutral element `(0, 1)` on `EdwardsPoint a d`. -/
def edZero (a d : F) : EdwardsPoint a d :=
  ⟨0, 1, by ring⟩

/-- Point of order 2 `(0, -1)` on `EdwardsPoint a d`. -/
def edTors2 (a d : F) : EdwardsPoint a d :=
  ⟨0, -1, by ring⟩

/-- Negation `(-x, y)` on `EdwardsPoint a d`. -/
def edNeg {a d : F} (P : EdwardsPoint a d) : EdwardsPoint a d :=
  ⟨-P.x, P.y, by linear_combination P.eq⟩

/-- Unified complete twisted Edwards addition law on `EdwardsPoint a d`. -/
def edAdd {a d : F} (h2 : (2 : F) ≠ 0) (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (P Q : EdwardsPoint a d) : EdwardsPoint a d where
  x := (P.x * Q.y + P.y * Q.x) / (1 + d * P.x * Q.x * P.y * Q.y)
  y := (P.y * Q.y - a * P.x * Q.x) / (1 - d * P.x * Q.x * P.y * Q.y)
  eq := by
    obtain ⟨hden1, hden2⟩ := edwards_complete h2 hsq hnsq P Q
    have h1 : (1 + d * P.x * Q.x * P.y * Q.y) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
    have h2' : (1 - d * P.x * Q.x * P.y * Q.y) ^ 2 ≠ 0 := pow_ne_zero 2 hden2
    have hpoly := edAdd_closure_poly P.eq Q.eq
    set d1 := 1 + d * P.x * Q.x * P.y * Q.y
    set d2 := 1 - d * P.x * Q.x * P.y * Q.y
    set Nx := P.x * Q.y + P.y * Q.x
    set Ny := P.y * Q.y - a * P.x * Q.x
    apply mul_right_cancel₀ (mul_ne_zero h1 h2')
    calc
      (a * (Nx / d1) ^ 2 + (Ny / d2) ^ 2) * (d1 ^ 2 * d2 ^ 2)
          = a * (Nx ^ 2 / d1 ^ 2 * d1 ^ 2) * d2 ^ 2 + (Ny ^ 2 / d2 ^ 2 * d2 ^ 2) * d1 ^ 2 := by
              rw [div_pow, div_pow]; ring
      _ = a * Nx ^ 2 * d2 ^ 2 + Ny ^ 2 * d1 ^ 2 := by
              rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2']
      _ = d1 ^ 2 * d2 ^ 2 + d * Nx ^ 2 * Ny ^ 2 := hpoly
      _ = d1 ^ 2 * d2 ^ 2 + d * (Nx ^ 2 / d1 ^ 2 * d1 ^ 2) * (Ny ^ 2 / d2 ^ 2 * d2 ^ 2) := by
              rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2']
      _ = (1 + d * (Nx / d1) ^ 2 * (Ny / d2) ^ 2) * (d1 ^ 2 * d2 ^ 2) := by
              rw [div_pow, div_pow]; ring

lemma edAdd_zero_left {a d : F} (h2 : (2 : F) ≠ 0) (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (P : EdwardsPoint a d) :
    edAdd h2 hsq hnsq (edZero a d) P = P := by
  apply EdwardsPoint.ext <;> simp [edAdd, edZero]

lemma edAdd_zero_right {a d : F} (h2 : (2 : F) ≠ 0) (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (P : EdwardsPoint a d) :
    edAdd h2 hsq hnsq P (edZero a d) = P := by
  apply EdwardsPoint.ext <;> simp [edAdd, edZero]

lemma edAdd_comm {a d : F} (h2 : (2 : F) ≠ 0) (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (P Q : EdwardsPoint a d) :
    edAdd h2 hsq hnsq P Q = edAdd h2 hsq hnsq Q P := by
  apply EdwardsPoint.ext
  · simp only [edAdd]; congr 1 <;> ring
  · simp only [edAdd]; congr 1 <;> ring

lemma edAdd_neg_left {a d : F} (h2 : (2 : F) ≠ 0) (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (P : EdwardsPoint a d) :
    edAdd h2 hsq hnsq (edNeg P) P = edZero a d := by
  obtain ⟨_, hden2⟩ := edwards_complete h2 hsq hnsq (edNeg P) P
  apply EdwardsPoint.ext
  · simp only [edAdd, edNeg, edZero]
    have hnum : (-P.x) * P.y + P.y * P.x = 0 := by ring
    rw [hnum, zero_div]
  · simp only [edAdd, edNeg, edZero]
    have hnum : P.y * P.y - a * (-P.x) * P.x = a * P.x ^ 2 + P.y ^ 2 := by ring
    have hden : 1 - d * (-P.x) * P.x * P.y * P.y = 1 + d * P.x ^ 2 * P.y ^ 2 := by ring
    rw [hnum, hden, P.eq]
    have hden' : 1 + d * P.x ^ 2 * P.y ^ 2 ≠ 0 := by rwa [← hden]
    exact div_self hden'

lemma edAdd_tors2_left {a d : F} (h2 : (2 : F) ≠ 0) (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (P : EdwardsPoint a d) :
    (edAdd h2 hsq hnsq (edTors2 a d) P).x = -P.x ∧
      (edAdd h2 hsq hnsq (edTors2 a d) P).y = -P.y := by
  simp [edAdd, edTors2]

/-- On `EdwardsPoint a d` with `a ≠ d`, `x = 0 ↔ y = 1 ∨ y = -1`. -/
lemma ed_x_eq_zero_iff {a d : F} (had : a ≠ d) (P : EdwardsPoint a d) :
    P.x = 0 ↔ P.y = 1 ∨ P.y = -1 := by
  constructor
  · intro hx
    have heq := P.eq
    rw [hx] at heq
    have hy2 : P.y ^ 2 = 1 := by linear_combination heq
    exact sq_eq_one_iff.mp hy2
  · rintro (hy | hy)
    · have heq := P.eq
      rw [hy] at heq
      have hfac : (a - d) * P.x ^ 2 = 0 := by linear_combination heq
      have hx2 : P.x ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr had)
      exact eq_zero_of_pow_eq_zero hx2
    · have heq := P.eq
      rw [hy] at heq
      have hfac : (a - d) * P.x ^ 2 = 0 := by linear_combination heq
      have hx2 : P.x ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr had)
      exact eq_zero_of_pow_eq_zero hx2

lemma ed_one_sub_y_ne_zero {a d : F} (had : a ≠ d) {P : EdwardsPoint a d} (hx : P.x ≠ 0) :
    1 - P.y ≠ 0 := by
  intro hc
  exact hx ((ed_x_eq_zero_iff had P).mpr (Or.inl (sub_eq_zero.mp hc).symm))

lemma ed_one_add_y_ne_zero {a d : F} (had : a ≠ d) {P : EdwardsPoint a d} (hx : P.x ≠ 0) :
    1 + P.y ≠ 0 := by
  intro hc
  exact hx ((ed_x_eq_zero_iff had P).mpr (Or.inr (eq_neg_of_add_eq_zero_right hc)))

end CompletenessAndLaw

section AlgebraicHelpers

variable {F : Type*} [Field F]

/-- Algebraic curve-preservation identity for `(x, y) ↦ ((a-d)(1+y)/(1-y), 2(a-d)(1+y)/((1-y)x))`. -/
lemma edToWeier_eq_alg {a d x y : F} (hx : x ≠ 0) (h1my : 1 - y ≠ 0)
    (heq : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    (2 * (a - d) * (1 + y) / ((1 - y) * x)) ^ 2 =
      ((a - d) * (1 + y) / (1 - y)) ^ 3 +
      2 * (a + d) * ((a - d) * (1 + y) / (1 - y)) ^ 2 +
      (a - d) ^ 2 * ((a - d) * (1 + y) / (1 - y)) := by
  have ha_eq : a = (1 - y ^ 2 + d * x ^ 2 * y ^ 2) / x ^ 2 := by
    field_simp [hx]; linear_combination heq
  rw [ha_eq]
  field_simp [h1my, hx]
  ring

/-- Algebraic helper for `(0, -1) + (x, y)` coordinate match on `edWeierCurve a d`. -/
lemma edToWeier_tors2_alg {a d x y : F} (hx : x ≠ 0) (h1my : 1 - y ≠ 0) (h1py : 1 + y ≠ 0)
    (heq : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    let X := (a - d) * (1 + y) / (1 - y)
    let L := 2 / x
    let X3 := L ^ 2 - 2 * (a + d) - 0 - X
    (a - d) * (1 + -y) / (1 - -y) = X3 ∧
      2 * (a - d) * (1 + -y) / ((1 - -y) * -x) = -(L * (X3 - 0) + 0) := by
  intro X L X3
  have ha_eq : a = (1 - y ^ 2 + d * x ^ 2 * y ^ 2) / x ^ 2 := by
    field_simp [hx]; linear_combination heq
  simp only [X3, L, X]
  rw [ha_eq]
  constructor
  · field_simp [h1my, h1py, hx]; ring
  · field_simp [h1my, h1py, hx]; ring

/-- Algebraic helper for doubling `(x, y) + (x, y)` (`y ≠ 0`) coordinate match. -/
lemma edToWeier_dbl_alg {a d x y : F} (h2 : (2 : F) ≠ 0) (had' : a - d ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (h1my : 1 - y ≠ 0) (h1py : 1 + y ≠ 0)
    (heq : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hden1 : 1 + d * x * x * y * y ≠ 0) (hden2 : 1 - d * x * x * y * y ≠ 0)
    (h1my3 : 1 - (y * y - a * x * x) / (1 - d * x * x * y * y) ≠ 0) :
    let x3 := (x * y + y * x) / (1 + d * x * x * y * y)
    let y3 := (y * y - a * x * x) / (1 - d * x * x * y * y)
    let X1 := (a - d) * (1 + y) / (1 - y)
    let Y1 := 2 * (a - d) * (1 + y) / ((1 - y) * x)
    let L := (3 * X1 ^ 2 + 4 * (a + d) * X1 + (a - d) ^ 2) / (2 * Y1)
    let X3 := L ^ 2 - 2 * (a + d) - X1 - X1
    (a - d) * (1 + y3) / (1 - y3) = X3 ∧
      2 * (a - d) * (1 + y3) / ((1 - y3) * x3) = -(L * (X3 - X1) + Y1) := by
  intro x3 y3 X1 Y1 L X3
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have ha_eq : a = (1 - y ^ 2 + d * x ^ 2 * y ^ 2) / x ^ 2 := by
    field_simp [hx]; linear_combination heq
  have had_eq : a - d = (1 - y) * (1 + y) * (1 - d * x ^ 2) / x ^ 2 := by
    rw [ha_eq]; field_simp [hx]; ring
  have h1mdx2 : 1 - d * x ^ 2 ≠ 0 := by
    intro hc
    apply had'
    rw [had_eq, hc, mul_zero, zero_div]
  have hapd_eq : a + d = (1 - y ^ 2 + d * x ^ 2 * (1 + y ^ 2)) / x ^ 2 := by
    rw [ha_eq]; field_simp [hx]; ring
  have h1py3 : 1 + y3 = 2 * y ^ 2 * (1 - d * x ^ 2) / (1 - d * x * x * y * y) := by
    simp only [y3]
    rw [one_add_div hden2]
    congr 1
    linear_combination -heq
  have h1my3_eq : 1 - y3 = 2 * (1 - y) * (1 + y) / (1 - d * x * x * y * y) := by
    simp only [y3]
    rw [one_sub_div hden2]
    congr 1
    linear_combination heq
  have hX1_eq : X1 = (1 + y) ^ 2 * (1 - d * x ^ 2) / x ^ 2 := by
    simp only [X1]; rw [had_eq]; field_simp [hx, h1my]
  have hY1_eq : Y1 = 2 * (1 + y) ^ 2 * (1 - d * x ^ 2) / x ^ 3 := by
    simp only [Y1]; rw [had_eq]; field_simp [hx, h1my]
  have hL_eq : L = (2 + y - d * x ^ 2 * y) / x := by
    simp only [L]
    rw [hX1_eq, hY1_eq, had_eq, hapd_eq]
    field_simp [h2, h4, hx, h1py, h1mdx2]
    ring
  have hXed_eq : (a - d) * (1 + y3) / (1 - y3) = y ^ 2 * (1 - d * x ^ 2) ^ 2 / x ^ 2 := by
    rw [had_eq, h1py3, h1my3_eq]
    have hdiv : (2 * y ^ 2 * (1 - d * x ^ 2) / (1 - d * x * x * y * y)) /
        (2 * (1 - y) * (1 + y) / (1 - d * x * x * y * y)) =
        2 * y ^ 2 * (1 - d * x ^ 2) / (2 * (1 - y) * (1 + y)) :=
      div_div_div_cancel_right₀ hden2 _ _
    rw [mul_div_assoc, hdiv]
    field_simp [h2, hx, h1my, h1py]
    try ring
  have hX_match : (a - d) * (1 + y3) / (1 - y3) = X3 := by
    rw [hXed_eq]
    simp only [X3]
    rw [hL_eq, hapd_eq, hX1_eq]
    field_simp [hx]
    ring
  have hY_match : 2 * (a - d) * (1 + y3) / ((1 - y3) * x3) = -(L * (X3 - X1) + Y1) := by
    have hx3_eq : x3 = 2 * x * y / (1 + d * x * x * y * y) := by
      simp only [x3]; congr 1; ring
    have hYed : 2 * (a - d) * (1 + y3) / ((1 - y3) * x3) =
        y * (1 - d * x ^ 2) ^ 2 * (1 + d * x * x * y * y) / x ^ 3 := by
      have hre : 2 * (a - d) * (1 + y3) / ((1 - y3) * x3) =
          2 * ((a - d) * (1 + y3) / (1 - y3)) / x3 := by
        rw [mul_assoc (2 : F), ← div_div, mul_div_assoc]
      rw [hre, hXed_eq, hx3_eq]
      field_simp [h2, hx, hy, hden1]
      try ring
    rw [hYed, ← hX_match, hXed_eq, hL_eq, hX1_eq, hY1_eq]
    field_simp [hx]
    ring
  exact ⟨hX_match, hY_match⟩

/-- Factored algebraic helper for generic distinct-`y²` addition X and Y coordinates.
Uses the exact cancellation of `a - d` from the secant slope `L` and of `(1 - ε)(y₁ + y₂)`
from `(a - d)(1 + y₃)/(1 - y₃)` so every `ring` step stays low-degree and instant. -/
lemma ed_add_generic_alg {a d x1 y1 x2 y2 : F}
    (h2 : (2 : F) ≠ 0) (had' : a - d ≠ 0)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (h1my1 : 1 - y1 ≠ 0) (h1py1 : 1 + y1 ≠ 0)
    (h1my2 : 1 - y2 ≠ 0) (h1py2 : 1 + y2 ≠ 0) (hy12 : y1 - y2 ≠ 0) (hy1p2 : y1 + y2 ≠ 0)
    (hNx : x1 * y2 + y1 * x2 ≠ 0)
    (heq1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (heq2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (h1pe : 1 + d * x1 * x2 * y1 * y2 ≠ 0) (h1me : 1 - d * x1 * x2 * y1 * y2 ≠ 0)
    (h1my3 : 1 - (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2) ≠ 0) :
    let x3 := (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2)
    let y3 := (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2)
    let X1 := (a - d) * (1 + y1) / (1 - y1)
    let Y1 := 2 * (a - d) * (1 + y1) / ((1 - y1) * x1)
    let X2 := (a - d) * (1 + y2) / (1 - y2)
    let Y2 := 2 * (a - d) * (1 + y2) / ((1 - y2) * x2)
    let L := (Y1 - Y2) / (X1 - X2)
    let X3 := L ^ 2 - 2 * (a + d) - X1 - X2
    (a - d) * (1 + y3) / (1 - y3) = X3 ∧
      2 * (a - d) * (1 + y3) / ((1 - y3) * x3) = -(L * (X3 - X1) + Y1) := by
  intro x3 y3 X1 Y1 X2 Y2 L X3
  have hy2sq : y1 ^ 2 - y2 ^ 2 ≠ 0 := by
    have h : y1 ^ 2 - y2 ^ 2 = (y1 - y2) * (y1 + y2) := by ring
    rw [h]; exact mul_ne_zero hy12 hy1p2
  have hD : x1 ^ 2 * x2 ^ 2 * (y1 ^ 2 - y2 ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx1) (pow_ne_zero 2 hx2)) hy2sq
  have hd_eq : d = ((1 - y2 ^ 2) * x1 ^ 2 - (1 - y1 ^ 2) * x2 ^ 2) /
      (x1 ^ 2 * x2 ^ 2 * (y1 ^ 2 - y2 ^ 2)) := by
    field_simp [hx1, hx2, hy2sq]
    linear_combination -(x2 ^ 2 * heq1 - x1 ^ 2 * heq2)
  have ha_eq : a = ((1 - y2 ^ 2) * x1 ^ 2 * y1 ^ 2 - (1 - y1 ^ 2) * x2 ^ 2 * y2 ^ 2) /
      (x1 ^ 2 * x2 ^ 2 * (y1 ^ 2 - y2 ^ 2)) := by
    field_simp [hx1, hx2, hy2sq]
    linear_combination -(x2 ^ 2 * y2 ^ 2 * heq1 - x1 ^ 2 * y1 ^ 2 * heq2)
  -- Step 1: Compact slope L independent of a and d
  have hL_eq : L = (x2 * (1 + y1) * (1 - y2) - x1 * (1 + y2) * (1 - y1)) /
      (x1 * x2 * (y1 - y2)) := by
    have hXsub : X1 - X2 = 2 * (a - d) * (y1 - y2) / ((1 - y1) * (1 - y2)) := by
      simp only [X1, X2]; field_simp [h1my1, h1my2]; ring
    have hYsub : Y1 - Y2 = 2 * (a - d) * (x2 * (1 + y1) * (1 - y2) - x1 * (1 + y2) * (1 - y1)) /
        ((1 - y1) * (1 - y2) * x1 * x2) := by
      simp only [Y1, Y2]; field_simp [h1my1, h1my2, hx1, hx2]
    simp only [L]
    rw [hYsub, hXsub]
    field_simp [h2, had', h1my1, h1my2, hx1, hx2, hy12]
  -- Step 2: Factored (a - d), (1 + y3), (1 - y3)
  have had_eq : a - d = (1 - y1 ^ 2) * (1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) /
      (x1 ^ 2 * x2 ^ 2 * (y1 ^ 2 - y2 ^ 2)) := by
    rw [ha_eq, hd_eq]; field_simp [hD]; ring
  set f1 : F := (1 + y1 * y2) * x1 * x2 * (y1 - y2) -
      (1 - y2 ^ 2) * x1 ^ 2 * y1 + (1 - y1 ^ 2) * x2 ^ 2 * y2 with hf1_def
  set f2 : F := (1 - y1 * y2) * x1 * x2 * (y1 + y2) +
      (1 - y2 ^ 2) * x1 ^ 2 * y1 + (1 - y1 ^ 2) * x2 ^ 2 * y2 with hf2_def
  have h1py3_eq : 1 + y3 = f1 / (x1 * x2 * (y1 - y2) * (1 - d * x1 * x2 * y1 * y2)) := by
    simp only [y3, f1]
    have hnum : 1 + (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2) =
        ((1 + y1 * y2) - x1 * x2 * (a + d * y1 * y2)) / (1 - d * x1 * x2 * y1 * y2) := by
      rw [one_add_div h1me]; congr 1; ring
    rw [hnum]
    have hapd : a + d * y1 * y2 =
        ((1 - y2 ^ 2) * x1 ^ 2 * y1 - (1 - y1 ^ 2) * x2 ^ 2 * y2) /
          (x1 ^ 2 * x2 ^ 2 * (y1 - y2)) := by
      rw [ha_eq, hd_eq]
      field_simp [hD, hx1, hx2, hy12, hy1p2, hy2sq]
      ring
    rw [hapd]
    field_simp [hx1, hx2, hy12, h1me]
    ring
  have h1my3_eq : 1 - y3 = f2 / (x1 * x2 * (y1 + y2) * (1 - d * x1 * x2 * y1 * y2)) := by
    simp only [y3, f2]
    have hnum : 1 - (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2) =
        ((1 - y1 * y2) + x1 * x2 * (a - d * y1 * y2)) / (1 - d * x1 * x2 * y1 * y2) := by
      rw [one_sub_div h1me]; congr 1; ring
    rw [hnum]
    have hamd : a - d * y1 * y2 =
        ((1 - y2 ^ 2) * x1 ^ 2 * y1 + (1 - y1 ^ 2) * x2 ^ 2 * y2) /
          (x1 ^ 2 * x2 ^ 2 * (y1 + y2)) := by
      rw [ha_eq, hd_eq]
      field_simp [hD, hx1, hx2, hy12, hy1p2, hy2sq]
      ring
    rw [hamd]
    field_simp [hx1, hx2, hy1p2, h1me]
    ring
  have hf2_ne : f2 ≠ 0 := by
    intro hc
    apply h1my3
    change 1 - y3 = 0
    rw [h1my3_eq, hc, zero_div]
  -- Step 3: Compact formula for X3_ed
  have hXed_eq : (a - d) * (1 + y3) / (1 - y3) =
      (1 - y1 ^ 2) * (1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) * f1 /
        (x1 ^ 2 * x2 ^ 2 * (y1 - y2) ^ 2 * f2) := by
    rw [had_eq, h1py3_eq, h1my3_eq]
    have hdiv : (f1 / (x1 * x2 * (y1 - y2) * (1 - d * x1 * x2 * y1 * y2))) /
        (f2 / (x1 * x2 * (y1 + y2) * (1 - d * x1 * x2 * y1 * y2))) =
        f1 * (y1 + y2) / (f2 * (y1 - y2)) := by
      have hd1 : x1 * x2 * (y1 - y2) * (1 - d * x1 * x2 * y1 * y2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hx1 hx2) hy12) h1me
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
          div_eq_div_iff (mul_ne_zero hd1 hf2_ne) (mul_ne_zero hf2_ne hy12)]
      ring
    rw [mul_div_assoc, hdiv, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hD (mul_ne_zero hf2_ne hy12))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx1) (pow_ne_zero 2 hx2))
            (pow_ne_zero 2 hy12)) hf2_ne)]
    ring
  -- Step 4: Match X3_ed = X3_W via single-denominator rational forms + div_eq_div_iff
  set NL : F := x2 * (1 + y1) * (1 - y2) - x1 * (1 + y2) * (1 - y1) with hNL_def
  have hX1_rat : X1 = (1 + y1) ^ 2 * (1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) /
      (x1 ^ 2 * x2 ^ 2 * (y1 ^ 2 - y2 ^ 2)) := by
    simp only [X1]; rw [had_eq]; field_simp [hD, h1my1]; ring
  have hX2_rat : X2 = (1 - y1 ^ 2) * (1 + y2) ^ 2 * (x2 ^ 2 - x1 ^ 2) /
      (x1 ^ 2 * x2 ^ 2 * (y1 ^ 2 - y2 ^ 2)) := by
    simp only [X2]; rw [had_eq]; field_simp [hD, h1my2]; ring
  have hY1_rat : Y1 = 2 * (1 + y1) ^ 2 * (1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) /
      (x1 ^ 3 * x2 ^ 2 * (y1 ^ 2 - y2 ^ 2)) := by
    simp only [Y1]; rw [had_eq]; field_simp [hD, hx1, h1my1]; ring
  set NX3 : F := NL ^ 2 * (y1 + y2) -
      (2 * ((1 - y2 ^ 2) * x1 ^ 2 * (1 + y1 ^ 2) - (1 - y1 ^ 2) * x2 ^ 2 * (1 + y2 ^ 2)) +
        (1 + y1) ^ 2 * (1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) +
        (1 - y1 ^ 2) * (1 + y2) ^ 2 * (x2 ^ 2 - x1 ^ 2)) * (y1 - y2) with hNX3_def
  have hX3_rat : X3 = NX3 / (x1 ^ 2 * x2 ^ 2 * (y1 - y2) ^ 2 * (y1 + y2)) := by
    simp only [X3]
    rw [hL_eq, hX1_rat, hX2_rat, ha_eq, hd_eq, hNX3_def]
    field_simp [hD, hx1, hx2, hy12, hy1p2, hy2sq]
    try ring
  have hdenX_ed : x1 ^ 2 * x2 ^ 2 * (y1 - y2) ^ 2 * f2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx1) (pow_ne_zero 2 hx2))
      (pow_ne_zero 2 hy12)) hf2_ne
  have hdenX_W : x1 ^ 2 * x2 ^ 2 * (y1 - y2) ^ 2 * (y1 + y2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx1) (pow_ne_zero 2 hx2))
      (pow_ne_zero 2 hy12)) hy1p2
  have hX_poly : (1 - y1 ^ 2) * (1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) * f1 * (y1 + y2) = NX3 * f2 := by
    rw [hf1_def, hf2_def, hNX3_def, hNL_def]
    ring
  have hX_match : (a - d) * (1 + y3) / (1 - y3) = X3 := by
    rw [hXed_eq, hX3_rat, div_eq_div_iff hdenX_ed hdenX_W]
    linear_combination (x1 ^ 2 * x2 ^ 2 * (y1 - y2) ^ 2) * hX_poly
  -- Step 5: Match Y3_ed = Y3_W via factored common factor (1 - y2^2)*(x2^2 - x1^2)*(1 + y1)
  have hY_match : 2 * (a - d) * (1 + y3) / ((1 - y3) * x3) = -(L * (X3 - X1) + Y1) := by
    set N1pe : F := x1 * x2 * (y1 ^ 2 - y2 ^ 2) +
        ((1 - y2 ^ 2) * x1 ^ 2 - (1 - y1 ^ 2) * x2 ^ 2) * y1 * y2 with hN1pe_def
    have h1pe_rat : 1 + d * x1 * x2 * y1 * y2 = N1pe / (x1 * x2 * (y1 ^ 2 - y2 ^ 2)) := by
      rw [hd_eq, hN1pe_def]
      field_simp [hD, hx1, hx2, hy2sq]
      try ring
    have hYed_eq : 2 * (a - d) * (1 + y3) / ((1 - y3) * x3) =
        2 * ((a - d) * (1 + y3) / (1 - y3)) * (1 + d * x1 * x2 * y1 * y2) /
          (x1 * y2 + y1 * x2) := by
      simp only [x3]
      field_simp [h1my3, hNx, h1pe]
      try ring
    have hYL_rat : 2 * (a - d) * (1 + y3) / ((1 - y3) * x3) =
        ((1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) * (1 + y1) * (2 * (1 - y1) * f1 * N1pe)) /
          (x1 ^ 3 * x2 ^ 3 * (y1 - y2) ^ 3 * (y1 + y2) * f2 * (x1 * y2 + y1 * x2)) := by
      rw [hYed_eq, hXed_eq, h1pe_rat]
      field_simp [hx1, hx2, hy12, hy1p2, hy2sq, hf2_ne, hNx]
      ring
    have hYR_rat : -(L * (X3 - X1) + Y1) =
        ((1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) * (1 + y1) *
          (-(NL * ((1 - y1) * f1 * (y1 + y2) - (1 + y1) * (y1 - y2) * f2) +
            2 * (1 + y1) * x2 * (y1 - y2) ^ 2 * f2))) /
          (x1 ^ 3 * x2 ^ 3 * (y1 - y2) ^ 3 * (y1 + y2) * f2) := by
      rw [← hX_match, hXed_eq, hL_eq, hX1_rat, hY1_rat]
      field_simp [hD, hx1, hx2, hy12, hy1p2, hy2sq, hf2_ne]
      try ring
    have hdenY_R : x1 ^ 3 * x2 ^ 3 * (y1 - y2) ^ 3 * (y1 + y2) * f2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx1) (pow_ne_zero 3 hx2))
        (pow_ne_zero 3 hy12)) hy1p2) hf2_ne
    have hdenY_L : x1 ^ 3 * x2 ^ 3 * (y1 - y2) ^ 3 * (y1 + y2) * f2 * (x1 * y2 + y1 * x2) ≠ 0 :=
      mul_ne_zero hdenY_R hNx
    have hY_poly : 2 * (1 - y1) * f1 * N1pe =
        -(NL * ((1 - y1) * f1 * (y1 + y2) - (1 + y1) * (y1 - y2) * f2) +
          2 * (1 + y1) * x2 * (y1 - y2) ^ 2 * f2) * (x1 * y2 + y1 * x2) := by
      rw [hf1_def, hf2_def, hNL_def, hN1pe_def]
      ring
    rw [hYL_rat, hYR_rat, div_eq_div_iff hdenY_L hdenY_R]
    linear_combination ((1 - y2 ^ 2) * (x2 ^ 2 - x1 ^ 2) * (1 + y1) *
      (x1 ^ 3 * x2 ^ 3 * (y1 - y2) ^ 3 * (y1 + y2) * f2)) * hY_poly
  exact ⟨hX_match, hY_match⟩

end AlgebraicHelpers

section WeierstrassIsomorphism

variable {F : Type*} [Field F] [DecidableEq F]

/-- Associated Mathlib Weierstrass curve `W_{a,d} : Y² = X³ + 2(a + d) X² + (a - d)² X`,
obtained by scaling the Montgomery curve `4/(a-d) * V² = U³ + 2(a+d)/(a-d) * U² + U`
by `(X, Y) = ((a-d) U, 2(a-d) V)`. -/
def edWeierCurve (a d : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 2 * (a + d)
  a₃ := 0
  a₄ := (a - d) ^ 2
  a₆ := 0

omit [DecidableEq F] in
lemma edWeier_equation (a d X Y : F) :
    (edWeierCurve a d).Equation X Y ↔
      Y ^ 2 = X ^ 3 + 2 * (a + d) * X ^ 2 + (a - d) ^ 2 * X := by
  rw [Affine.equation_iff]
  simp only [edWeierCurve]
  constructor <;> intro h <;> linear_combination h

omit [DecidableEq F] in
lemma edWeier_negY (a d X Y : F) : (edWeierCurve a d).negY X Y = -Y := by
  simp [Affine.negY, edWeierCurve]

omit [DecidableEq F] in
/-- Exact discriminant of `edWeierCurve a d`: `Δ = 256 a d (a - d)⁴`. -/
theorem edWeier_discriminant (a d : F) :
    (edWeierCurve a d).Δ = 256 * a * d * (a - d) ^ 4 := by
  simp only [edWeierCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

omit [DecidableEq F] in
/-- Nonsingularity of `edWeierCurve a d` under `(2 : F) ≠ 0`, `a ≠ 0`, `IsSquare a`, `¬ IsSquare d`. -/
theorem edWeier_discriminant_ne_zero {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) :
    (edWeierCurve a d).Δ ≠ 0 := by
  have hd : d ≠ 0 := d_ne_zero_of_not_isSquare hnsq
  have had : a - d ≠ 0 := sub_ne_zero.mpr (a_ne_d_of_sq_not_sq hsq hnsq)
  have h256 : (256 : F) ≠ 0 := by
    have h : (256 : F) = 2 ^ 8 := by norm_num
    rw [h]
    exact pow_ne_zero 8 h2
  rw [edWeier_discriminant]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h256 ha) hd) (pow_ne_zero 4 had)

omit [DecidableEq F] in
lemma point_some_ext {W : WeierstrassCurve.Affine F} {x1 y1 x2 y2 : F}
    {h1 : W.Nonsingular x1 y1} {h2 : W.Nonsingular x2 y2}
    (hx : x1 = x2) (hy : y1 = y2) :
    (Point.some x1 y1 h1 : W.Point) = Point.some x2 y2 h2 :=
  (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩

omit [DecidableEq F] in
/-- Under `IsSquare a` and `¬ IsSquare d`, `(0, 0)` is the ONLY affine 2-torsion point
on `edWeierCurve a d`: every point with `X ≠ 0` has `Y ≠ 0`. -/
lemma weier_y_ne_zero_of_x_ne_zero {a d X Y : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (heq : (edWeierCurve a d).Equation X Y) (hX : X ≠ 0) :
    Y ≠ 0 := by
  rw [edWeier_equation] at heq
  intro hY
  rw [hY] at heq
  have hfac : X * (X ^ 2 + 2 * (a + d) * X + (a - d) ^ 2) = 0 := by linear_combination -heq
  have hquad : X ^ 2 + 2 * (a + d) * X + (a - d) ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hX
  have hsq_ad : (X + a + d) ^ 2 = 4 * a * d := by linear_combination hquad
  rcases hsq with ⟨s, hs⟩
  have hs2 : s ^ 2 = a := by linear_combination -hs
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs2; exact ha (by linear_combination -hs2)
  have h2s : 2 * s ≠ 0 := mul_ne_zero h2 hs0
  apply hnsq
  refine ⟨(X + a + d) / (2 * s), ?_⟩
  field_simp [h2s]
  linear_combination -hsq_ad + 4 * d * hs2

omit [DecidableEq F] in
/-- Under `IsSquare a` and `¬ IsSquare d`, `X + (a - d) ≠ 0` for EVERY affine point `(X, Y)`
on `edWeierCurve a d`. -/
lemma weier_x_add_sub_ne_zero {a d X Y : F} (h2 : (2 : F) ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (heq : (edWeierCurve a d).Equation X Y) :
    X + (a - d) ≠ 0 := by
  have had : a - d ≠ 0 := sub_ne_zero.mpr (a_ne_d_of_sq_not_sq hsq hnsq)
  rw [edWeier_equation] at heq
  intro hc
  have hX : X = -(a - d) := eq_neg_of_add_eq_zero_left hc
  rw [hX] at heq
  have hY2 : Y ^ 2 = 4 * d * (a - d) ^ 2 := by linear_combination heq
  have hden : 2 * (a - d) ≠ 0 := mul_ne_zero h2 had
  apply hnsq
  refine ⟨Y / (2 * (a - d)), ?_⟩
  field_simp [hden]
  linear_combination -hY2

omit [DecidableEq F] in
lemma edToWeier_zero_zero_ns {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) :
    (edWeierCurve a d).Nonsingular 0 0 := by
  have hΔ := edWeier_discriminant_ne_zero h2 ha hsq hnsq
  rw [← (edWeierCurve a d).equation_iff_nonsingular_of_Δ_ne_zero hΔ, edWeier_equation]
  ring

omit [DecidableEq F] in
lemma edToWeier_ns {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    (P : EdwardsPoint a d) (hx : P.x ≠ 0) :
    (edWeierCurve a d).Nonsingular
      ((a - d) * (1 + P.y) / (1 - P.y))
      (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x)) := by
  have hΔ := edWeier_discriminant_ne_zero h2 ha hsq hnsq
  have had : a ≠ d := a_ne_d_of_sq_not_sq hsq hnsq
  have h1my : 1 - P.y ≠ 0 := ed_one_sub_y_ne_zero had hx
  rw [← (edWeierCurve a d).equation_iff_nonsingular_of_Δ_ne_zero hΔ, edWeier_equation]
  exact edToWeier_eq_alg hx h1my P.eq

/-- Forward map `EdwardsPoint a d → (edWeierCurve a d).Point`. -/
def edToWeier {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) (P : EdwardsPoint a d) :
    (edWeierCurve a d).Point :=
  if hx : P.x = 0 then
    if P.y = 1 then Point.zero
    else Point.some 0 0 (edToWeier_zero_zero_ns h2 ha hsq hnsq)
  else
    Point.some ((a - d) * (1 + P.y) / (1 - P.y))
      (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x))
      (edToWeier_ns h2 ha hsq hnsq P hx)

/-- Inverse map `(edWeierCurve a d).Point → EdwardsPoint a d`. -/
def weierToEd {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) :
    (edWeierCurve a d).Point → EdwardsPoint a d
  | Point.zero => edZero a d
  | Point.some X Y h =>
      if hX : X = 0 then edTors2 a d
      else
        { x := 2 * X / Y
          y := (X - (a - d)) / (X + (a - d))
          eq := by
            have hY : Y ≠ 0 := weier_y_ne_zero_of_x_ne_zero h2 ha hsq hnsq h.1 hX
            have hXad : X + (a - d) ≠ 0 := weier_x_add_sub_ne_zero h2 hsq hnsq h.1
            have heq := (edWeier_equation a d X Y).mp h.1
            field_simp [hY, hXad]
            linear_combination -(4 * (a - d) * X) * heq }

lemma edToWeier_zero {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) :
    edToWeier h2 ha hsq hnsq (edZero a d) = 0 := by
  simp [edToWeier, edZero, Point.zero_def]

lemma edToWeier_tors2 {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) :
    edToWeier h2 ha hsq hnsq (edTors2 a d) =
      Point.some 0 0 (edToWeier_zero_zero_ns h2 ha hsq hnsq) := by
  have hm1 : (-1 : F) ≠ 1 := by
    intro hc; exact h2 (by linear_combination -hc)
  simp [edToWeier, edTors2, hm1]

lemma edToWeier_ne {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d)
    {P : EdwardsPoint a d} (hx : P.x ≠ 0) :
    edToWeier h2 ha hsq hnsq P =
      Point.some ((a - d) * (1 + P.y) / (1 - P.y))
        (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x))
        (edToWeier_ns h2 ha hsq hnsq P hx) := by
  simp [edToWeier, hx]

/-- Left inverse: `weierToEd (edToWeier P) = P`. -/
theorem weierToEd_edToWeier {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) (P : EdwardsPoint a d) :
    weierToEd h2 ha hsq hnsq (edToWeier h2 ha hsq hnsq P) = P := by
  have had : a ≠ d := a_ne_d_of_sq_not_sq hsq hnsq
  have had' : a - d ≠ 0 := sub_ne_zero.mpr had
  by_cases hx : P.x = 0
  · rcases (ed_x_eq_zero_iff had P).mp hx with hy1 | hym1
    · have hP : P = edZero a d := EdwardsPoint.ext hx hy1
      rw [hP, edToWeier_zero, Point.zero_def]
      rfl
    · have hP : P = edTors2 a d := EdwardsPoint.ext hx hym1
      rw [hP, edToWeier_tors2]
      simp [weierToEd]
  · have h1my : 1 - P.y ≠ 0 := ed_one_sub_y_ne_zero had hx
    have h1py : 1 + P.y ≠ 0 := ed_one_add_y_ne_zero had hx
    have hX0 : (a - d) * (1 + P.y) / (1 - P.y) ≠ 0 :=
      div_ne_zero (mul_ne_zero had' h1py) h1my
    have hY0 : 2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero h2 had') h1py) (mul_ne_zero h1my hx)
    have hXsub_rat : (a - d) * (1 + P.y) / (1 - P.y) - (a - d) = 2 * (a - d) * P.y / (1 - P.y) := by
      field_simp [h1my]; ring
    have hXadd_rat : (a - d) * (1 + P.y) / (1 - P.y) + (a - d) = 2 * (a - d) / (1 - P.y) := by
      field_simp [h1my]; ring
    rw [edToWeier_ne h2 ha hsq hnsq hx]
    simp only [weierToEd, hX0, ↓reduceDIte]
    apply EdwardsPoint.ext
    · field_simp [h2, had', h1my, h1py, hx, hY0]
    · dsimp only
      rw [hXsub_rat, hXadd_rat]
      field_simp [h2, had', h1my]

/-- Right inverse: `edToWeier (weierToEd Q) = Q`. -/
theorem edToWeier_weierToEd {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) (Q : (edWeierCurve a d).Point) :
    edToWeier h2 ha hsq hnsq (weierToEd h2 ha hsq hnsq Q) = Q := by
  have had : a ≠ d := a_ne_d_of_sq_not_sq hsq hnsq
  have had' : a - d ≠ 0 := sub_ne_zero.mpr had
  cases Q with
  | zero =>
    change edToWeier h2 ha hsq hnsq (edZero a d) = Point.zero
    rw [edToWeier_zero, Point.zero_def]
  | some X Y h =>
    by_cases hX : X = 0
    · subst hX
      have hY0 : Y = 0 := by
        have heq := (edWeier_equation a d 0 Y).mp h.1
        have hY2 : Y ^ 2 = 0 := by linear_combination heq
        exact eq_zero_of_pow_eq_zero hY2
      simp only [weierToEd, ↓reduceDIte]
      rw [edToWeier_tors2]
      exact point_some_ext rfl hY0.symm
    · have hY : Y ≠ 0 := weier_y_ne_zero_of_x_ne_zero h2 ha hsq hnsq h.1 hX
      have hXad : X + (a - d) ≠ 0 := weier_x_add_sub_ne_zero h2 hsq hnsq h.1
      have hxne : 2 * X / Y ≠ 0 := div_ne_zero (mul_ne_zero h2 hX) hY
      have h1py_rat : 1 + (X - (a - d)) / (X + (a - d)) = 2 * X / (X + (a - d)) := by
        field_simp [hXad]; ring
      have h1my_rat : 1 - (X - (a - d)) / (X + (a - d)) = 2 * (a - d) / (X + (a - d)) := by
        field_simp [hXad]; ring
      simp only [weierToEd, hX, ↓reduceDIte]
      rw [edToWeier_ne h2 ha hsq hnsq hxne]
      apply point_some_ext
      · rw [h1py_rat, h1my_rat]
        field_simp [h2, had', hXad]
      · rw [h1py_rat, h1my_rat]
        field_simp [h2, had', hX, hY, hXad]

/-- Explicit bijection `EdwardsPoint a d ≃ (edWeierCurve a d).Point`. -/
def edToWeierEquiv {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) :
    EdwardsPoint a d ≃ (edWeierCurve a d).Point where
  toFun := edToWeier h2 ha hsq hnsq
  invFun := weierToEd h2 ha hsq hnsq
  left_inv := weierToEd_edToWeier h2 ha hsq hnsq
  right_inv := edToWeier_weierToEd h2 ha hsq hnsq

lemma edToWeier_neg {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) (P : EdwardsPoint a d) :
    edToWeier h2 ha hsq hnsq (edNeg P) = -(edToWeier h2 ha hsq hnsq P) := by
  have had : a ≠ d := a_ne_d_of_sq_not_sq hsq hnsq
  by_cases hx : P.x = 0
  · rcases (ed_x_eq_zero_iff had P).mp hx with hy1 | hym1
    · have hP : P = edZero a d := EdwardsPoint.ext hx hy1
      have hn : edNeg (edZero a d) = edZero a d := by
        apply EdwardsPoint.ext <;> simp [edNeg, edZero]
      rw [hP, hn, edToWeier_zero, neg_zero]
    · have hP : P = edTors2 a d := EdwardsPoint.ext hx hym1
      have hn : edNeg (edTors2 a d) = edTors2 a d := by
        apply EdwardsPoint.ext <;> simp [edNeg, edTors2]
      rw [hP, hn, edToWeier_tors2, Point.neg_some]
      exact point_some_ext rfl (by rw [edWeier_negY, neg_zero])
  · have hnx : (edNeg P).x ≠ 0 := neg_ne_zero.mpr hx
    rw [edToWeier_ne h2 ha hsq hnsq hnx, edToWeier_ne h2 ha hsq hnsq hx, Point.neg_some]
    apply point_some_ext rfl
    rw [edWeier_negY]
    simp only [edNeg, mul_neg, div_neg]

/-- Addition with the 2-torsion point `(0, -1)` corresponds to `(0, 0) + edToWeier P`. -/
lemma edToWeier_add_tors2 {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) (P : EdwardsPoint a d) :
    edToWeier h2 ha hsq hnsq (edAdd h2 hsq hnsq (edTors2 a d) P) =
      edToWeier h2 ha hsq hnsq (edTors2 a d) + edToWeier h2 ha hsq hnsq P := by
  have had : a ≠ d := a_ne_d_of_sq_not_sq hsq hnsq
  have had' : a - d ≠ 0 := sub_ne_zero.mpr had
  by_cases hx : P.x = 0
  · rcases (ed_x_eq_zero_iff had P).mp hx with hy1 | hym1
    · have hP : P = edZero a d := EdwardsPoint.ext hx hy1
      rw [hP, edAdd_zero_right, edToWeier_zero, add_zero]
    · have hP : P = edTors2 a d := EdwardsPoint.ext hx hym1
      have hsum : edAdd h2 hsq hnsq (edTors2 a d) (edTors2 a d) = edZero a d := by
        apply EdwardsPoint.ext <;> simp [edAdd, edTors2, edZero]
      rw [hP, hsum, edToWeier_zero, edToWeier_tors2]
      rw [Point.add_of_Y_eq rfl (by rw [edWeier_negY, neg_zero])]
  · have h1my : 1 - P.y ≠ 0 := ed_one_sub_y_ne_zero had hx
    have h1py : 1 + P.y ≠ 0 := ed_one_add_y_ne_zero had hx
    have hXne : (0 : F) ≠ (a - d) * (1 + P.y) / (1 - P.y) :=
      (div_ne_zero (mul_ne_zero had' h1py) h1my).symm
    obtain ⟨hx', hy'⟩ := edAdd_tors2_left h2 hsq hnsq P
    have hx'ne : (edAdd h2 hsq hnsq (edTors2 a d) P).x ≠ 0 := by rw [hx']; exact neg_ne_zero.mpr hx
    rw [edToWeier_ne h2 ha hsq hnsq hx'ne, edToWeier_tors2, edToWeier_ne h2 ha hsq hnsq hx,
        Point.add_of_X_ne hXne]
    have hsl : (edWeierCurve a d).slope 0 ((a - d) * (1 + P.y) / (1 - P.y)) 0
        (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x)) = 2 / P.x := by
      rw [Affine.slope_of_X_ne hXne]
      field_simp [had', h1my, h1py, hx]
      ring
    obtain ⟨hX, hY⟩ := edToWeier_tors2_alg hx h1my h1py P.eq
    apply point_some_ext
    · rw [hy', Affine.addX, hsl]; simp only [edWeierCurve, zero_mul, add_zero]; exact hX
    · rw [hx', hy', Affine.addY, Affine.negAddY, Affine.addX, edWeier_negY, hsl]
      simp only [edWeierCurve, zero_mul, add_zero]
      simpa only [add_zero] using hY

/-- Doubling homomorphism: `edToWeier (edAdd P P) = edToWeier P + edToWeier P`. -/
lemma edToWeier_add_self {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) (P : EdwardsPoint a d) :
    edToWeier h2 ha hsq hnsq (edAdd h2 hsq hnsq P P) =
      edToWeier h2 ha hsq hnsq P + edToWeier h2 ha hsq hnsq P := by
  have had : a ≠ d := a_ne_d_of_sq_not_sq hsq hnsq
  have had' : a - d ≠ 0 := sub_ne_zero.mpr had
  by_cases hx : P.x = 0
  · rcases (ed_x_eq_zero_iff had P).mp hx with hy1 | hym1
    · have hP : P = edZero a d := EdwardsPoint.ext hx hy1
      rw [hP, edAdd_zero_left, edToWeier_zero, add_zero]
    · have hP : P = edTors2 a d := EdwardsPoint.ext hx hym1
      rw [hP]
      exact edToWeier_add_tors2 h2 ha hsq hnsq (edTors2 a d)
  · have h1my : 1 - P.y ≠ 0 := ed_one_sub_y_ne_zero had hx
    have h1py : 1 + P.y ≠ 0 := ed_one_add_y_ne_zero had hx
    have hY0 : 2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero h2 had') h1py) (mul_ne_zero h1my hx)
    have hYn : 2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x) ≠
        (edWeierCurve a d).negY ((a - d) * (1 + P.y) / (1 - P.y))
          (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x)) := by
      rw [edWeier_negY]
      intro hc
      have h2Y : 2 * (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x)) = 0 := by
        linear_combination hc
      exact hY0 ((mul_eq_zero.mp h2Y).resolve_left h2)
    by_cases hy0 : P.y = 0
    · have hax2 : a * P.x ^ 2 = 1 := by
        have h := P.eq; rw [hy0] at h; linear_combination h
      have h2P : edAdd h2 hsq hnsq P P = edTors2 a d := by
        apply EdwardsPoint.ext
        · simp [edAdd, edTors2, hy0]
        · simp only [edAdd, edTors2, hy0, mul_zero, sub_zero, zero_sub, div_one]
          linear_combination -hax2
      rw [h2P, edToWeier_tors2, edToWeier_ne h2 ha hsq hnsq hx, Point.add_of_Y_ne hYn]
      have hsl : (edWeierCurve a d).slope ((a - d) * (1 + P.y) / (1 - P.y))
          ((a - d) * (1 + P.y) / (1 - P.y))
          (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x))
          (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x)) = 2 * a * P.x := by
        rw [Affine.slope_of_Y_ne rfl hYn, edWeier_negY]
        simp only [edWeierCurve, hy0, add_zero, sub_zero, div_one, one_mul, mul_one]
        have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
        have hden : 2 * (a - d) / P.x - -(2 * (a - d) / P.x) = 4 * (a - d) / P.x := by ring
        rw [hden]
        field_simp [h2, h4, had', hx]
        ring
      have haddX0 : (edWeierCurve a d).addX ((a - d) * (1 + P.y) / (1 - P.y))
          ((a - d) * (1 + P.y) / (1 - P.y))
          ((edWeierCurve a d).slope ((a - d) * (1 + P.y) / (1 - P.y))
            ((a - d) * (1 + P.y) / (1 - P.y))
            (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x))
            (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x))) = 0 := by
        rw [Affine.addX, hsl]
        simp only [edWeierCurve, hy0, add_zero, sub_zero, div_one, zero_mul]
        linear_combination 4 * a * hax2
      apply point_some_ext haddX0.symm
      rw [Affine.addY, Affine.negAddY, edWeier_negY, haddX0, hsl]
      simp only [hy0, add_zero, sub_zero, div_one, one_mul, zero_sub]
      field_simp [hx]
      linear_combination -2 * (a - d) * hax2
    · obtain ⟨hden1, hden2⟩ := edwards_complete h2 hsq hnsq P P
      have hx3ne : (edAdd h2 hsq hnsq P P).x ≠ 0 := by
        simp only [edAdd]
        have hnum : P.x * P.y + P.y * P.x = 2 * P.x * P.y := by ring
        rw [hnum]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hx) hy0) hden1
      have h1my3 : 1 - (edAdd h2 hsq hnsq P P).y ≠ 0 := ed_one_sub_y_ne_zero had hx3ne
      rw [edToWeier_ne h2 ha hsq hnsq hx3ne, edToWeier_ne h2 ha hsq hnsq hx, Point.add_of_Y_ne hYn]
      have hsl : (edWeierCurve a d).slope ((a - d) * (1 + P.y) / (1 - P.y))
          ((a - d) * (1 + P.y) / (1 - P.y))
          (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x))
          (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x)) =
          (3 * ((a - d) * (1 + P.y) / (1 - P.y)) ^ 2 +
            4 * (a + d) * ((a - d) * (1 + P.y) / (1 - P.y)) + (a - d) ^ 2) /
          (2 * (2 * (a - d) * (1 + P.y) / ((1 - P.y) * P.x))) := by
        rw [Affine.slope_of_Y_ne rfl hYn, edWeier_negY]
        simp only [edWeierCurve]
        congr 1 <;> ring
      obtain ⟨hX, hY⟩ := edToWeier_dbl_alg h2 had' hx hy0 h1my h1py P.eq hden1 hden2 h1my3
      apply point_some_ext
      · rw [Affine.addX, hsl]; simp only [edWeierCurve, edAdd, zero_mul, add_zero]; exact hX
      · rw [Affine.addY, Affine.negAddY, Affine.addX, edWeier_negY, hsl]
        simp only [edWeierCurve, edAdd, zero_mul, add_zero]; exact hY

/-- Part (3): Full group homomorphism proof:
`edToWeier (edAdd P Q) = edToWeier P + edToWeier Q` for EVERY pair `P, Q : EdwardsPoint a d`. -/
theorem edToWeier_add {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) (P Q : EdwardsPoint a d) :
    edToWeier h2 ha hsq hnsq (edAdd h2 hsq hnsq P Q) =
      edToWeier h2 ha hsq hnsq P + edToWeier h2 ha hsq hnsq Q := by
  have had : a ≠ d := a_ne_d_of_sq_not_sq hsq hnsq
  have had' : a - d ≠ 0 := sub_ne_zero.mpr had
  by_cases hx1 : P.x = 0
  · rcases (ed_x_eq_zero_iff had P).mp hx1 with hy1 | hym1
    · have hP : P = edZero a d := EdwardsPoint.ext hx1 hy1
      rw [hP, edAdd_zero_left, edToWeier_zero, zero_add]
    · have hP : P = edTors2 a d := EdwardsPoint.ext hx1 hym1
      rw [hP]
      exact edToWeier_add_tors2 h2 ha hsq hnsq Q
  · by_cases hx2 : Q.x = 0
    · rw [edAdd_comm h2 hsq hnsq P Q, add_comm]
      rcases (ed_x_eq_zero_iff had Q).mp hx2 with hy2 | hym2
      · have hQ : Q = edZero a d := EdwardsPoint.ext hx2 hy2
        rw [hQ, edAdd_zero_left, edToWeier_zero, zero_add]
      · have hQ : Q = edTors2 a d := EdwardsPoint.ext hx2 hym2
        rw [hQ]
        exact edToWeier_add_tors2 h2 ha hsq hnsq P
    · have h1my1 : 1 - P.y ≠ 0 := ed_one_sub_y_ne_zero had hx1
      have h1py1 : 1 + P.y ≠ 0 := ed_one_add_y_ne_zero had hx1
      have h1my2 : 1 - Q.y ≠ 0 := ed_one_sub_y_ne_zero had hx2
      have h1py2 : 1 + Q.y ≠ 0 := ed_one_add_y_ne_zero had hx2
      by_cases hy_eq : P.y = Q.y
      · have hcoeff : a - d * P.y ^ 2 ≠ 0 := by
          have h : (a - d * P.y ^ 2) * P.x ^ 2 = (1 - P.y) * (1 + P.y) := by
            linear_combination P.eq
          intro hc; rw [hc, zero_mul] at h
          exact mul_ne_zero h1my1 h1py1 h.symm
        have hx2eq : P.x ^ 2 = Q.x ^ 2 := by
          have h : (a - d * P.y ^ 2) * (P.x ^ 2 - Q.x ^ 2) = 0 := by
            have hq := Q.eq; rw [← hy_eq] at hq
            linear_combination P.eq - hq
          exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hcoeff)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2eq with hx_eq | hx_neg
        · have hPQ : Q = P := EdwardsPoint.ext hx_eq.symm hy_eq.symm
          rw [hPQ]
          exact edToWeier_add_self h2 ha hsq hnsq P
        · have hQneg : Q = edNeg P :=
            EdwardsPoint.ext (by simp only [edNeg]; linear_combination hx_neg) hy_eq.symm
          rw [hQneg, edAdd_comm h2 hsq hnsq P (edNeg P), edAdd_neg_left,
              edToWeier_zero, edToWeier_neg, add_neg_cancel]
      · by_cases hy_opp : P.y + Q.y = 0
        · have hy2_eq : Q.y = -P.y := eq_neg_of_add_eq_zero_right hy_opp
          have hcoeff : a - d * P.y ^ 2 ≠ 0 := by
            have h : (a - d * P.y ^ 2) * P.x ^ 2 = (1 - P.y) * (1 + P.y) := by
              linear_combination P.eq
            intro hc; rw [hc, zero_mul] at h
            exact mul_ne_zero h1my1 h1py1 h.symm
          have hx2eq : P.x ^ 2 = Q.x ^ 2 := by
            have h : (a - d * P.y ^ 2) * (P.x ^ 2 - Q.x ^ 2) = 0 := by
              have hq := Q.eq; rw [hy2_eq] at hq
              linear_combination P.eq - hq
            exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hcoeff)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2eq with hx_eq | hx_neg
          · have hQ : Q = edAdd h2 hsq hnsq (edTors2 a d) (edNeg P) := by
              obtain ⟨hx', hy'⟩ := edAdd_tors2_left h2 hsq hnsq (edNeg P)
              apply EdwardsPoint.ext
              · rw [hx']; simp [edNeg, hx_eq]
              · rw [hy']; simp [edNeg, hy2_eq]
            have hPQ : edAdd h2 hsq hnsq P Q = edTors2 a d := by
              obtain ⟨_, hden2⟩ := edwards_complete h2 hsq hnsq P Q
              apply EdwardsPoint.ext
              · simp only [edAdd, edTors2]
                have hnum : P.x * Q.y + P.y * Q.x = 0 := by rw [← hx_eq, hy2_eq]; ring
                rw [hnum, zero_div]
              · simp only [edAdd, edTors2]
                have hnum : P.y * Q.y - a * P.x * Q.x = -(a * P.x ^ 2 + P.y ^ 2) := by
                  rw [← hx_eq, hy2_eq]; ring
                have hden : 1 - d * P.x * Q.x * P.y * Q.y = 1 + d * P.x ^ 2 * P.y ^ 2 := by
                  rw [← hx_eq, hy2_eq]; ring
                rw [hnum, hden, P.eq]
                have hden' : 1 + d * P.x ^ 2 * P.y ^ 2 ≠ 0 := by rwa [← hden]
                rw [neg_div, div_self hden']
            rw [hPQ, hQ, edToWeier_add_tors2, edToWeier_neg]
            abel
          · have hQx : Q.x = -P.x := by linear_combination hx_neg
            have hQ : Q = edAdd h2 hsq hnsq (edTors2 a d) P := by
              obtain ⟨hx', hy'⟩ := edAdd_tors2_left h2 hsq hnsq P
              apply EdwardsPoint.ext
              · rw [hx']; exact hQx
              · rw [hy']; exact hy2_eq
            have hPQ : edAdd h2 hsq hnsq P Q =
                edAdd h2 hsq hnsq (edTors2 a d) (edAdd h2 hsq hnsq P P) := by
              obtain ⟨hx', hy'⟩ := edAdd_tors2_left h2 hsq hnsq (edAdd h2 hsq hnsq P P)
              apply EdwardsPoint.ext
              · rw [hx']
                simp only [edAdd]
                have h1 : P.x * Q.y + P.y * Q.x = -(P.x * P.y + P.y * P.x) := by
                  rw [hy2_eq, hQx]; ring
                have h2' : 1 + d * P.x * Q.x * P.y * Q.y = 1 + d * P.x * P.x * P.y * P.y := by
                  rw [hy2_eq, hQx]; ring
                rw [h1, h2', neg_div]
              · rw [hy']
                simp only [edAdd]
                have h1 : P.y * Q.y - a * P.x * Q.x = -(P.y * P.y - a * P.x * P.x) := by
                  rw [hy2_eq, hQx]; ring
                have h2' : 1 - d * P.x * Q.x * P.y * Q.y = 1 - d * P.x * P.x * P.y * P.y := by
                  rw [hy2_eq, hQx]; ring
                rw [h1, h2', neg_div]
            rw [hPQ, hQ, edToWeier_add_tors2, edToWeier_add_self, edToWeier_add_tors2]
            abel
        · have hy12 : P.y - Q.y ≠ 0 := sub_ne_zero.mpr hy_eq
          have hy2sq : P.y ^ 2 - Q.y ^ 2 ≠ 0 := by
            have h : P.y ^ 2 - Q.y ^ 2 = (P.y - Q.y) * (P.y + Q.y) := by ring
            rw [h]; exact mul_ne_zero hy12 hy_opp
          obtain ⟨hden1, hden2⟩ := edwards_complete h2 hsq hnsq P Q
          have hNx : P.x * Q.y + P.y * Q.x ≠ 0 := by
            intro h0
            have hpy_ne : P.y ≠ 0 := by
              intro hpy0
              rw [hpy0, zero_mul, add_zero] at h0
              exact hy_eq (by rw [hpy0, (mul_eq_zero.mp h0).resolve_left hx1])
            have hsq0 : P.x ^ 2 * Q.y ^ 2 = P.y ^ 2 * Q.x ^ 2 := by
              linear_combination (P.x * Q.y - P.y * Q.x) * h0
            have hrel : (P.y ^ 2 - Q.y ^ 2) * P.y ^ 2 * (1 - d * P.x ^ 2 * Q.y ^ 2) = 0 := by
              linear_combination -P.y ^ 2 * (P.y ^ 2 * Q.eq - Q.y ^ 2 * P.eq) +
                (-a * P.y ^ 2 + d * P.y ^ 2 * Q.y ^ 2) * hsq0
            have h1md : 1 - d * P.x ^ 2 * Q.y ^ 2 = 0 :=
              (mul_eq_zero.mp hrel).resolve_left (mul_ne_zero hy2sq (pow_ne_zero 2 hpy_ne))
            exact hden1 (by linear_combination h1md + d * P.x * Q.y * h0)
          have hx3ne : (edAdd h2 hsq hnsq P Q).x ≠ 0 := div_ne_zero hNx hden1
          have h1my3 : 1 - (edAdd h2 hsq hnsq P Q).y ≠ 0 := ed_one_sub_y_ne_zero had hx3ne
          have hXne : (a - d) * (1 + P.y) / (1 - P.y) ≠ (a - d) * (1 + Q.y) / (1 - Q.y) := by
            intro hc
            have h' := hc
            field_simp [h1my1, h1my2] at h'
            have h2y : 2 * (P.y - Q.y) = 0 := by linear_combination h'
            exact hy12 ((mul_eq_zero.mp h2y).resolve_left h2)
          obtain ⟨hX, hY⟩ := ed_add_generic_alg h2 had' hx1 hx2 h1my1 h1py1 h1my2 h1py2
            hy12 hy_opp hNx P.eq Q.eq hden1 hden2 h1my3
          rw [edToWeier_ne h2 ha hsq hnsq hx3ne, edToWeier_ne h2 ha hsq hnsq hx1,
              edToWeier_ne h2 ha hsq hnsq hx2, Point.add_of_X_ne hXne]
          apply point_some_ext
          · rw [Affine.addX, Affine.slope_of_X_ne hXne]
            simp only [edWeierCurve, edAdd, zero_mul, add_zero]
            exact hX
          · rw [Affine.addY, Affine.negAddY, Affine.addX, edWeier_negY, Affine.slope_of_X_ne hXne]
            simp only [edWeierCurve, edAdd, zero_mul, add_zero]
            exact hY

/-- Associativity of the unified twisted Edwards addition law, proved via injectivity of
`edToWeier` into Mathlib's `AddCommGroup` `(edWeierCurve a d).Point`. -/
theorem edAdd_assoc {a d : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hsq : IsSquare a) (hnsq : ¬ IsSquare d) (P Q R : EdwardsPoint a d) :
    edAdd h2 hsq hnsq (edAdd h2 hsq hnsq P Q) R =
      edAdd h2 hsq hnsq P (edAdd h2 hsq hnsq Q R) := by
  apply (edToWeierEquiv h2 ha hsq hnsq).injective
  simp only [edToWeierEquiv, Equiv.coe_fn_mk, edToWeier_add]
  exact add_assoc _ _ _

/-- Bundled complete twisted Edwards curve point type carrying its completeness hypotheses,
so Lean's typeclass search equips it with a canonical `AddCommGroup` instance. -/
structure CompleteEdwards (F : Type*) [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (a d : F) (ha : a ≠ 0) (hsq : IsSquare a) (hnsq : ¬ IsSquare d) where
  pt : EdwardsPoint a d

instance completeEdwardsZero
    {h2 : (2 : F) ≠ 0} {a d : F} {ha : a ≠ 0} {hsq : IsSquare a} {hnsq : ¬ IsSquare d} :
    Zero (CompleteEdwards F h2 a d ha hsq hnsq) :=
  ⟨⟨edZero a d⟩⟩

instance completeEdwardsAdd
    {h2 : (2 : F) ≠ 0} {a d : F} {ha : a ≠ 0} {hsq : IsSquare a} {hnsq : ¬ IsSquare d} :
    Add (CompleteEdwards F h2 a d ha hsq hnsq) :=
  ⟨fun P Q => ⟨edAdd h2 hsq hnsq P.pt Q.pt⟩⟩

instance completeEdwardsNeg
    {h2 : (2 : F) ≠ 0} {a d : F} {ha : a ≠ 0} {hsq : IsSquare a} {hnsq : ¬ IsSquare d} :
    Neg (CompleteEdwards F h2 a d ha hsq hnsq) :=
  ⟨fun P => ⟨edNeg P.pt⟩⟩

/-- Part (2): Full `AddCommGroup` instance on complete twisted Edwards curves `E_{a,d}`
using the unified twisted Edwards addition law (`edAdd`, `edZero`, `edNeg`). -/
instance completeEdwardsAddCommGroup
    {h2 : (2 : F) ≠ 0} {a d : F} {ha : a ≠ 0} {hsq : IsSquare a} {hnsq : ¬ IsSquare d} :
    AddCommGroup (CompleteEdwards F h2 a d ha hsq hnsq) where
  add_assoc P Q R := congrArg CompleteEdwards.mk (edAdd_assoc h2 ha hsq hnsq P.pt Q.pt R.pt)
  zero_add P := congrArg CompleteEdwards.mk (edAdd_zero_left h2 hsq hnsq P.pt)
  add_zero P := congrArg CompleteEdwards.mk (edAdd_zero_right h2 hsq hnsq P.pt)
  neg_add_cancel P := congrArg CompleteEdwards.mk (edAdd_neg_left h2 hsq hnsq P.pt)
  add_comm P Q := congrArg CompleteEdwards.mk (edAdd_comm h2 hsq hnsq P.pt Q.pt)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Part (4): Explicit `AddEquiv` group isomorphism between the complete twisted Edwards curve
`CompleteEdwards F h2 a d ha hsq hnsq` and Mathlib's `(edWeierCurve a d).Point`. -/
def edToWeierAddEquiv
    {h2 : (2 : F) ≠ 0} {a d : F} {ha : a ≠ 0} {hsq : IsSquare a} {hnsq : ¬ IsSquare d} :
    CompleteEdwards F h2 a d ha hsq hnsq ≃+ (edWeierCurve a d).Point where
  toFun P := edToWeier h2 ha hsq hnsq P.pt
  invFun Q := ⟨weierToEd h2 ha hsq hnsq Q⟩
  left_inv P := congrArg CompleteEdwards.mk (weierToEd_edToWeier h2 ha hsq hnsq P.pt)
  right_inv Q := edToWeier_weierToEd h2 ha hsq hnsq Q
  map_add' P Q := edToWeier_add h2 ha hsq hnsq P.pt Q.pt

end WeierstrassIsomorphism

end TwistedEdwards
