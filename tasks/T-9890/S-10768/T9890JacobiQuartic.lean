import Mathlib.Tactic

/-!
# T-9890 (D-02): Extended Jacobi Quartic Unified Addition, Completeness, and Birational Map

Self-contained Lean 4 formalization over an arbitrary field `{K : Type*} [Field K]` of the
extended Jacobi quartic elliptic curve model `J_{a,d} : y^2 = d*x^4 + 2*a*x^2 + 1`
(Billet–Joye 2003 / Hisil–Carter–Dawson 2009):

1. **Unified addition curve soundness (`jacAdd_sound`):**
   Covers distinct points and doubling uniformly whenever `jacDen d x1 x2 ≠ 0`.
2. **Group-law structural axioms:**
   Commutativity (`jacAdd_comm`), two-sided neutral element `(0, 1)` (`jacAdd_neutral_right`,
   `jacAdd_neutral_left`), two-sided inverse cancellation `P + (-P) = (0, 1)` (`jacAdd_inv_right`,
   `jacAdd_inv_left`), negation-equivariance `(-P) + (-Q) = -(P + Q)` (`jacAdd_neg_equiv`),
   and 2-torsion `(0, -1)` shift & involution (`jacAdd_two_torsion_shift`, `jacAdd_two_torsion_inv`).
3. **Non-square completeness (`jacDen_ne_zero_of_nonsquare`):**
   `(∀ u : K, u^2 ≠ d) → ∀ x1 x2 : K, jacDen d x1 x2 ≠ 0`.
4. **Two-sided birational equivalence `J_{a,d} ↔ W_{a,d}` (`(2 : K) ≠ 0`):**
   Forward soundness (`jacToW_sound`), forward-inverse roundtrip (`wToJac_jacToW`),
   inverse soundness (`wToJac_sound`), and inverse-forward roundtrip (`jacToW_wToJac`).

Scope: pure algebraic curve-model formalization; makes no `o(sqrt(r))` ECDLP claim.
-/

namespace ECDLP.JacobiQuartic

/-- Extended Jacobi quartic curve `J_{a,d} : y^2 = d * x^4 + 2 * a * x^2 + 1`. -/
def OnJacobi {K : Type*} [Field K] (a d x y : K) : Prop :=
  y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1

/-- Unified addition denominator `1 - d * x1^2 * x2^2`. -/
def jacDen {K : Type*} [Field K] (d x1 x2 : K) : K :=
  1 - d * x1 ^ 2 * x2 ^ 2

/-- Unified addition `x`-coordinate `(x1*y2 + y1*x2) / jacDen d x1 x2`. -/
def jacAddX {K : Type*} [Field K] (d x1 y1 x2 y2 : K) : K :=
  (x1 * y2 + y1 * x2) / jacDen d x1 x2

/-- Unified addition `y`-coordinate. -/
def jacAddY {K : Type*} [Field K] (a d x1 y1 x2 y2 : K) : K :=
  ((1 + d * x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) +
    2 * d * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) / (jacDen d x1 x2) ^ 2

/-- 2-torsion Weierstrass cubic `W_{a,d} : V^2 = U^3 - 4*a*U^2 + 4*(a^2 - d)*U`. -/
def OnW2 {K : Type*} [Field K] (a d U V : K) : Prop :=
  V ^ 2 = U ^ 3 - 4 * a * U ^ 2 + 4 * (a ^ 2 - d) * U

/-- Birational map `J_{a,d} → W_{a,d}`, `U`-coordinate. -/
def jacToW_U {K : Type*} [Field K] (a x y : K) : K :=
  2 * (y + 1 + a * x ^ 2) / x ^ 2

/-- Birational map `J_{a,d} → W_{a,d}`, `V`-coordinate. -/
def jacToW_V {K : Type*} [Field K] (a x y : K) : K :=
  4 * (y + 1 + a * x ^ 2) / x ^ 3

/-- Inverse birational map `W_{a,d} → J_{a,d}`, `x`-coordinate. -/
def wToJac_x {K : Type*} [Field K] (U V : K) : K :=
  2 * U / V

/-- Inverse birational map `W_{a,d} → J_{a,d}`, `y`-coordinate. -/
def wToJac_y {K : Type*} [Field K] (a U V : K) : K :=
  2 * U ^ 2 * (U - 2 * a) / V ^ 2 - 1

-- ============================================================================
-- Section 1: Unified Addition Curve Soundness (Distinct Points & Doubling)
-- ============================================================================

private theorem jacAdd_poly_cofactor {K : Type*} [Field K] (a d x1 y1 x2 y2 : K) :
    let D := 1 - d * x1 ^ 2 * x2 ^ 2
    let U := 1 + d * x1 ^ 2 * x2 ^ 2
    let X3 := x1 * y2 + y1 * x2
    let Y3 := U * (y1 * y2 + 2 * a * x1 * x2) + 2 * d * x1 * x2 * (x1 ^ 2 + x2 ^ 2)
    let Q1 := d * x1 ^ 4 + 2 * a * x1 ^ 2 + 1
    let Q2 := d * x2 ^ 4 + 2 * a * x2 ^ 2 + 1
    let C1 := (U ^ 2 - 6 * d * x1 ^ 2 * x2 ^ 2) * y2 ^ 2 -
      d * x2 ^ 4 * (y1 ^ 2 + Q1) - 4 * d * x1 * x2 ^ 3 * y1 * y2 - 2 * a * D ^ 2 * x2 ^ 2
    let C2 := (U ^ 2 - 6 * d * x1 ^ 2 * x2 ^ 2) * Q1 -
      d * x1 ^ 4 * (y2 ^ 2 + Q2) - 4 * d * x1 ^ 3 * x2 * y1 * y2 - 2 * a * D ^ 2 * x1 ^ 2
    Y3 ^ 2 - (d * X3 ^ 4 + 2 * a * X3 ^ 2 * D ^ 2 + D ^ 4) =
      C1 * (y1 ^ 2 - Q1) + C2 * (y2 ^ 2 - Q2) := by
  dsimp only
  ring

/-- **Theorem 1 (Unified Addition Curve Soundness):**
For any `(x1, y1)` and `(x2, y2)` on `J_{a,d}` (including doubling `x1 = x2, y1 = y2`)
with `jacDen d x1 x2 ≠ 0`, `(jacAddX, jacAddY)` lies on `J_{a,d}`. -/
theorem jacAdd_sound {K : Type*} [Field K] (a d x1 y1 x2 y2 : K)
    (h1 : OnJacobi a d x1 y1) (h2 : OnJacobi a d x2 y2)
    (hden : jacDen d x1 x2 ≠ 0) :
    OnJacobi a d (jacAddX d x1 y1 x2 y2) (jacAddY a d x1 y1 x2 y2) := by
  unfold OnJacobi jacAddX jacAddY jacDen at *
  have hpoly := jacAdd_poly_cofactor a d x1 y1 x2 y2
  dsimp only at hpoly
  have h1' : y1 ^ 2 - (d * x1 ^ 4 + 2 * a * x1 ^ 2 + 1) = 0 := sub_eq_zero.mpr h1
  have h2' : y2 ^ 2 - (d * x2 ^ 4 + 2 * a * x2 ^ 2 + 1) = 0 := sub_eq_zero.mpr h2
  rw [h1', h2', mul_zero, mul_zero, add_zero] at hpoly
  have hnum :
      ((1 + d * x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) +
          2 * d * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) ^ 2 =
        d * (x1 * y2 + y1 * x2) ^ 4 +
        2 * a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 ^ 2 * x2 ^ 2) ^ 2 +
        (1 - d * x1 ^ 2 * x2 ^ 2) ^ 4 :=
    sub_eq_zero.mp hpoly
  field_simp [hden]
  linear_combination hnum

-- ============================================================================
-- Section 2: Group-Law Structural Axioms
-- ============================================================================

/-- **Theorem 2a (Commutativity):** `P + Q = Q + P`. -/
theorem jacAdd_comm {K : Type*} [Field K] (a d x1 y1 x2 y2 : K) :
    jacAddX d x2 y2 x1 y1 = jacAddX d x1 y1 x2 y2 ∧
    jacAddY a d x2 y2 x1 y1 = jacAddY a d x1 y1 x2 y2 := by
  unfold jacAddX jacAddY jacDen
  constructor
  · congr 1 <;> ring
  · congr 1
    · ring
    · congr 1; ring

/-- **Theorem 2b (Neutral Element `(0, 1)` — Right & Left):** `P + (0, 1) = P = (0, 1) + P`. -/
theorem jacAdd_neutral_right {K : Type*} [Field K] (a d x y : K) :
    jacAddX d x y 0 1 = x ∧ jacAddY a d x y 0 1 = y := by
  unfold jacAddX jacAddY jacDen
  constructor <;> simp

theorem jacAdd_neutral_left {K : Type*} [Field K] (a d x y : K) :
    jacAddX d 0 1 x y = x ∧ jacAddY a d 0 1 x y = y := by
  unfold jacAddX jacAddY jacDen
  constructor <;> simp

/-- **Theorem 2c (Inverse Cancellation `P + (-P) = (0, 1)` with `-P = (-x, y)`):** -/
theorem jacAdd_inv_right {K : Type*} [Field K] (a d x y : K)
    (hP : OnJacobi a d x y) (hden : jacDen d x (-x) ≠ 0) :
    jacAddX d x y (-x) y = 0 ∧ jacAddY a d x y (-x) y = 1 := by
  unfold OnJacobi jacAddX jacAddY jacDen at *
  constructor
  · have hnum : x * y + y * -x = 0 := by ring
    rw [hnum, zero_div]
  · rw [div_eq_one_iff_eq (pow_ne_zero 2 hden)]
    linear_combination (1 + d * x ^ 4) * hP

theorem jacAdd_inv_left {K : Type*} [Field K] (a d x y : K)
    (hP : OnJacobi a d x y) (hden : jacDen d (-x) x ≠ 0) :
    jacAddX d (-x) y x y = 0 ∧ jacAddY a d (-x) y x y = 1 := by
  have hden' : jacDen d x (-x) ≠ 0 := by
    unfold jacDen at hden ⊢
    convert hden using 1
    ring
  have hcomm := jacAdd_comm a d x y (-x) y
  have hinv := jacAdd_inv_right a d x y hP hden'
  exact ⟨hcomm.1.trans hinv.1, hcomm.2.trans hinv.2⟩

/-- **Theorem 2d (Negation-Equivariance `(-P) + (-Q) = -(P + Q)`):** -/
theorem jacAdd_neg_equiv {K : Type*} [Field K] (a d x1 y1 x2 y2 : K) :
    jacAddX d (-x1) y1 (-x2) y2 = -jacAddX d x1 y1 x2 y2 ∧
    jacAddY a d (-x1) y1 (-x2) y2 = jacAddY a d x1 y1 x2 y2 := by
  unfold jacAddX jacAddY jacDen
  constructor
  · rw [← neg_div]
    congr 1 <;> ring
  · congr 1
    · ring
    · congr 1; ring

/-- **Theorem 2e (2-Torsion `(0, -1)` Shift & Involution):**
`P + (0, -1) = (-x, -y)` and `(0, -1) + (0, -1) = (0, 1)`. -/
theorem jacAdd_two_torsion_shift {K : Type*} [Field K] (a d x y : K) :
    jacAddX d x y 0 (-1) = -x ∧ jacAddY a d x y 0 (-1) = -y := by
  unfold jacAddX jacAddY jacDen
  constructor <;> simp

theorem jacAdd_two_torsion_inv {K : Type*} [Field K] (a d : K) :
    jacAddX d 0 (-1) 0 (-1) = 0 ∧ jacAddY a d 0 (-1) 0 (-1) = 1 := by
  unfold jacAddX jacAddY jacDen
  constructor <;> simp

-- ============================================================================
-- Section 3: Non-Square Completeness Criterion
-- ============================================================================

/-- **Theorem 3 (Non-Square Completeness):**
If `d` is not a square in `K`, then `jacDen d x1 x2 = 1 - d * x1^2 * x2^2 ≠ 0`
for all `x1, x2 : K` (addition law is completely exception-free on `J_{a,d}(K)`). -/
theorem jacDen_ne_zero_of_nonsquare {K : Type*} [Field K] (d : K)
    (hnsq : ∀ u : K, u ^ 2 ≠ d) (x1 x2 : K) :
    jacDen d x1 x2 ≠ 0 := by
  unfold jacDen
  intro h0
  have hprod : d * (x1 * x2) ^ 2 = 1 := by linear_combination -h0
  have hx12 : x1 * x2 ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hprod
    exact zero_ne_one hprod
  apply hnsq (1 / (x1 * x2))
  rw [div_pow, one_pow, div_eq_iff (pow_ne_zero 2 hx12)]
  linear_combination -hprod

-- ============================================================================
-- Section 4: Two-Sided Birational Equivalence J_{a,d} <-> W_{a,d}
-- ============================================================================

private theorem four_ne_zero_of_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

private theorem eight_ne_zero_of_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (8 : K) ≠ 0 := by
  have h : (8 : K) = 2 * 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero (mul_ne_zero h2 h2) h2

/-- **Theorem 4a (Birational Forward Soundness `J_{a,d} → W_{a,d}`):** -/
theorem jacToW_sound {K : Type*} [Field K] (a d x y : K)
    (_h2 : (2 : K) ≠ 0) (hP : OnJacobi a d x y) (hx : x ≠ 0) :
    OnW2 a d (jacToW_U a x y) (jacToW_V a x y) := by
  unfold OnW2 jacToW_U jacToW_V
  unfold OnJacobi at hP
  field_simp [hx]
  linear_combination -8 * (y + 1 + a * x ^ 2) * hP

/-- **Theorem 4b (Forward-Inverse Roundtrip `wToJac ∘ jacToW = id`):** -/
theorem wToJac_jacToW {K : Type*} [Field K] (a d x y : K)
    (h2 : (2 : K) ≠ 0) (_hP : OnJacobi a d x y) (hx : x ≠ 0)
    (hV : jacToW_V a x y ≠ 0) :
    wToJac_x (jacToW_U a x y) (jacToW_V a x y) = x ∧
    wToJac_y a (jacToW_U a x y) (jacToW_V a x y) = y := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_two h2
  have hS : y + 1 + a * x ^ 2 ≠ 0 := by
    intro h0
    apply hV
    unfold jacToW_V
    rw [h0, mul_zero, zero_div]
  unfold wToJac_x wToJac_y jacToW_U jacToW_V
  constructor
  · field_simp [h2, h4, hx, hS]
    ring
  · field_simp [h2, h4, hx, hS]
    ring

/-- **Theorem 4c (Birational Inverse Soundness `W_{a,d} → J_{a,d}`):** -/
theorem wToJac_sound {K : Type*} [Field K] (a d U V : K)
    (_h2 : (2 : K) ≠ 0) (hW : OnW2 a d U V) (hV : V ≠ 0) :
    OnJacobi a d (wToJac_x U V) (wToJac_y a U V) := by
  unfold OnJacobi wToJac_x wToJac_y
  unfold OnW2 at hW
  field_simp [hV]
  linear_combination -4 * U ^ 3 * hW

/-- **Theorem 4d (Inverse-Forward Roundtrip `jacToW ∘ wToJac = id`):** -/
theorem jacToW_wToJac {K : Type*} [Field K] (a d U V : K)
    (h2 : (2 : K) ≠ 0) (_hW : OnW2 a d U V) (hU : U ≠ 0) (hV : V ≠ 0) :
    jacToW_U a (wToJac_x U V) (wToJac_y a U V) = U ∧
    jacToW_V a (wToJac_x U V) (wToJac_y a U V) = V := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_two h2
  have h8 : (8 : K) ≠ 0 := eight_ne_zero_of_two h2
  unfold jacToW_U jacToW_V wToJac_x wToJac_y
  constructor
  · field_simp [h2, h4, hU, hV]
    ring
  · field_simp [h2, h4, h8, hU, hV]
    ring

end ECDLP.JacobiQuartic
