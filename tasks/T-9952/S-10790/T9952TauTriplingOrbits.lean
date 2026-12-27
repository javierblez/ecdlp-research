import Mathlib.Tactic

/-!
# T-9952 (Wave R992 Step 3 on `T-0104`): `τ² = [-3]` Tripling Identity and `τ`-Orbit Cycle Structure

Machine-checks over arbitrary fields `[Field K]` and prime-order cyclic groups `ZMod r`:

1. **Exact Self-Composition (`tau_comp_eq_neg_tri`):**
   For `τ(x, y) = ((x³ + 4b)/(δ² x²), y(x³ - 8b)/(δ³ x³))` with `δ² = -3` and `(3 : K) ≠ 0`,
   proves `τ(τ(x, y)) = (triX b x, -triY b x y)`.
2. **Exact Chord-Tangent Tripling (`chord_dbl_add_eq_tri`, `tau_sq_eq_neg_chord_tri`):**
   Proves `chordAdd (dblX x y) (dblY x y) x y = (triX b x, triY b x y)` on `E_b : y² = x³ + b`,
   establishing the exact characteristic equation `τ(τ(P)) = [-3]P`.
3. **Correction of Prompt's `τ³ = [-3]` Slip (`eigen_sq_and_cube`, `eigen_cube_ne_neg_three`):**
   Proves `μ² = -3` and `μ³ = -3 * μ`, and proves `μ³ ≠ -3` whenever `(2 : K) ≠ 0` and
   `(3 : K) ≠ 0`, confirming that the true endomorphism identity is `τ² = [-3]` (while
   `τ³ = [-3] ∘ τ`).
4. **Uniform `τ`-Orbit Cycle Classification on Prime-Order `E(𝔽_p)` (`tau_orbit_period_uniform`,
   `tau_orbit_order_dvd_r_sub_one`, `tau_orbit_rel_neg_three`):**
   For prime `r` and unit `μ : (ZMod r)ˣ`, every nonzero element `x : ZMod r` has the exact
   same `τ`-cycle length `L = orderOf μ` dividing `r - 1` (while `0` is a fixed point of
   orbit size `1`), with `orderOf (μ²) ∣ L ∣ 2 * orderOf (μ²)`.
-/

namespace ECDLP.R992.TauTripling

/-- `j = 0` short-Weierstrass curve predicate `E_b : y^2 = x^3 + b`. -/
def OnJ0 {K : Type*} [Field K] (b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Affine chord addition on `E_b`. -/
def chordAddX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

def chordAddY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) * (x1 - chordAddX x1 y1 x2 y2) - y1

/-- Affine tangent doubling on `E_b` (`a = 0`). -/
def dblX {K : Type*} [Field K] (x y : K) : K :=
  (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x

def dblY {K : Type*} [Field K] (x y : K) : K :=
  (3 * x ^ 2 / (2 * y)) * (x - dblX x y) - y

/-- Explicit degree-3 CM self-endomorphism `τ = φ - φ² : E_b → E_b` (`δ = β - β²`, `δ² = -3`). -/
def tauX {K : Type*} [Field K] (b δ x : K) : K :=
  (x ^ 3 + 4 * b) / (δ ^ 2 * x ^ 2)

def tauY {K : Type*} [Field K] (b δ x y : K) : K :=
  y * (x ^ 3 - 8 * b) / (δ ^ 3 * x ^ 3)

/-- Explicit rational tripling map `[3]P` on `E_b : y^2 = x^3 + b`. -/
def triX {K : Type*} [Field K] (b x : K) : K :=
  (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) / (9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2)

def triY {K : Type*} [Field K] (b x y : K) : K :=
  y * (x ^ 3 - 8 * b) * (x ^ 9 + 228 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) /
    (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)

private lemma ne_zero_four {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

private lemma ne_zero_six {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (6 : K) ≠ 0 := by
  rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3

private lemma ne_zero_eight {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (8 : K) ≠ 0 := by
  rw [show (8 : K) = 4 * 2 by norm_num]; exact mul_ne_zero (ne_zero_four h2) h2

private lemma ne_zero_nine {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) : (9 : K) ≠ 0 := by
  rw [show (9 : K) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3

private lemma ne_zero_twentyseven {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) : (27 : K) ≠ 0 := by
  rw [show (27 : K) = 9 * 3 by norm_num]; exact mul_ne_zero (ne_zero_nine h3) h3

-- ============================================================================
-- Section 1: Exact Self-Composition τ(τ(P)) = (triX, -triY)
-- ============================================================================

/-- **Theorem 1 (Exact `τ ∘ τ` Rational-Map Composition):**
Over any `[Field K]` with `(3 : K) ≠ 0`, `δ² = -3`, `x ≠ 0`, and `x³ + 4b ≠ 0`,
`τ(τ(x, y)) = (triX b x, -triY b x y)`. -/
theorem tau_comp_eq_neg_tri {K : Type*} [Field K] (b δ x y : K)
    (h3 : (3 : K) ≠ 0) (hd : δ ^ 2 = -3) (hx : x ≠ 0) (hx4b : x ^ 3 + 4 * b ≠ 0) :
    tauX b δ (tauX b δ x) = triX b x ∧
    tauY b δ (tauX b δ x) (tauY b δ x y) = -triY b x y := by
  have h9 : (9 : K) ≠ 0 := ne_zero_nine h3
  have h27 : (27 : K) ≠ 0 := ne_zero_twentyseven h3
  have hd_ne : δ ≠ 0 := by
    intro h0
    rw [h0] at hd
    exact h3 (by linear_combination hd)
  have hd6 : δ ^ 6 = -27 := by
    calc δ ^ 6 = (δ ^ 2) ^ 3 := by ring
      _ = (-3) ^ 3 := by rw [hd]
      _ = -27 := by ring
  have htx : tauX b δ x = -(x ^ 3 + 4 * b) / (3 * x ^ 2) := by
    unfold tauX
    rw [hd]
    field_simp [h3, hx]
  have htx_ne : tauX b δ x ≠ 0 := by
    rw [htx]
    exact div_ne_zero (neg_ne_zero.mpr hx4b) (mul_ne_zero h3 (pow_ne_zero 2 hx))
  constructor
  · unfold tauX triX
    rw [hd]
    field_simp [h3, h9, hx, hx4b]
    ring
  · have hsplit : tauY b δ (tauX b δ x) (tauY b δ x y) =
        (y * (x ^ 3 - 8 * b) * ((tauX b δ x) ^ 3 - 8 * b)) / (δ ^ 6 * x ^ 3 * (tauX b δ x) ^ 3) := by
      unfold tauY
      field_simp [hd_ne, hx, htx_ne]
    rw [hsplit, hd6, htx]
    unfold triY
    have hneg_ne : -(x ^ 3 + 4 * b) ≠ 0 := neg_ne_zero.mpr hx4b
    field_simp [h3, h27, hx, hx4b, hneg_ne]
    ring

-- ============================================================================
-- Section 2: Exact Agreement with Affine Chord-Tangent Tripling [2]P + P
-- ============================================================================

/-- Closed-form doubling `x`-coordinate on `E_b`: `dblX x y = (x^4 - 8*b*x) / (4*(x^3 + b))`. -/
theorem dblX_closed {K : Type*} [Field K] (b x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hP : OnJ0 b x y) :
    dblX x y = (x ^ 4 - 8 * b * x) / (4 * (x ^ 3 + b)) := by
  have h4 : (4 : K) ≠ 0 := ne_zero_four h2
  unfold OnJ0 at hP
  have hcurv : x ^ 3 + b ≠ 0 := by rw [← hP]; exact pow_ne_zero 2 hy
  unfold dblX
  field_simp [h2, h4, hy, hcurv]
  rw [hP]
  ring

/-- Closed-form doubling `y`-coordinate on `E_b`: `dblY x y = (x^6 + 20*b*x^3 - 8*b^2) / (8*y*(x^3 + b))`. -/
theorem dblY_closed {K : Type*} [Field K] (b x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hP : OnJ0 b x y) :
    dblY x y = (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y * (x ^ 3 + b)) := by
  have h4 : (4 : K) ≠ 0 := ne_zero_four h2
  have h8 : (8 : K) ≠ 0 := ne_zero_eight h2
  have hdblX := dblX_closed b x y h2 hy hP
  unfold OnJ0 at hP
  have hcurv : x ^ 3 + b ≠ 0 := by rw [← hP]; exact pow_ne_zero 2 hy
  unfold dblY
  rw [hdblX]
  field_simp [h2, h4, h8, hy, hcurv]
  rw [hP]
  ring

/-- **Theorem 2a (Affine Chord-Tangent Tripling Equals `(triX, triY)`):**
For `(x, y)` on `E_b : y² = x³ + b` with `2 ≠ 0, 3 ≠ 0, x ≠ 0, y ≠ 0, x³ + 4b ≠ 0`,
`chordAdd (dblX x y) (dblY x y) x y = (triX b x, triY b x y)`. -/
theorem chord_dbl_add_eq_tri {K : Type*} [Field K] (b x y : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx4b : x ^ 3 + 4 * b ≠ 0) (hP : OnJ0 b x y) :
    chordAddX (dblX x y) (dblY x y) x y = triX b x ∧
    chordAddY (dblX x y) (dblY x y) x y = triY b x y := by
  have h4 : (4 : K) ≠ 0 := ne_zero_four h2
  have h6 : (6 : K) ≠ 0 := ne_zero_six h2 h3
  have h8 : (8 : K) ≠ 0 := ne_zero_eight h2
  have h9 : (9 : K) ≠ 0 := ne_zero_nine h3
  have h27 : (27 : K) ≠ 0 := ne_zero_twentyseven h3
  have hdblX := dblX_closed b x y h2 hy hP
  have hdblY := dblY_closed b x y h2 hy hP
  unfold OnJ0 at hP
  have hcurv : x ^ 3 + b ≠ 0 := by rw [← hP]; exact pow_ne_zero 2 hy
  have hdx : x - dblX x y = 3 * x * (x ^ 3 + 4 * b) / (4 * (x ^ 3 + b)) := by
    rw [hdblX]
    field_simp [h2, h4, hcurv]
    ring
  have hdy : y - dblY x y = (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (8 * y * (x ^ 3 + b)) := by
    rw [hdblY]
    field_simp [h2, h8, hy, hcurv]
    rw [hP]
    ring
  have hslope : (y - dblY x y) / (x - dblX x y) =
      (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) := by
    rw [hdy, hdx]
    field_simp [h2, h3, h4, h6, h8, hx, hy, hcurv, hx4b]
    ring
  have htriX : chordAddX (dblX x y) (dblY x y) x y = triX b x := by
    unfold chordAddX triX
    rw [hslope, hdblX]
    field_simp [h2, h3, h4, h6, h9, hx, hy, hcurv, hx4b]
    rw [hP]
    ring
  refine ⟨htriX, ?_⟩
  unfold chordAddY triY
  rw [htriX, hslope, hdblX, hdblY]
  unfold triX
  field_simp [h2, h3, h4, h6, h8, h9, h27, hx, hy, hcurv, hx4b]
  rw [hP]
  ring

/-- **Theorem 2b (Exact Characteristic Equation `τ(τ(P)) = [-3]P`):**
Combines `tau_comp_eq_neg_tri` and `chord_dbl_add_eq_tri`: `τ(τ(P)) = -( [2]P + P )`. -/
theorem tau_sq_eq_neg_chord_tri {K : Type*} [Field K] (b δ x y : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hd : δ ^ 2 = -3)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx4b : x ^ 3 + 4 * b ≠ 0) (hP : OnJ0 b x y) :
    tauX b δ (tauX b δ x) = chordAddX (dblX x y) (dblY x y) x y ∧
    tauY b δ (tauX b δ x) (tauY b δ x y) = -chordAddY (dblX x y) (dblY x y) x y := by
  have h1 := tau_comp_eq_neg_tri b δ x y h3 hd hx hx4b
  have h2' := chord_dbl_add_eq_tri b x y h2 h3 hx hy hx4b hP
  exact ⟨h1.1.trans h2'.1.symm, h1.2.trans (congrArg Neg.neg h2'.2.symm)⟩

-- ============================================================================
-- Section 3: Exact Eigenvalue Equations & Correction of the `τ³ = [-3]` Slip
-- ============================================================================

/-- **Theorem 3a (Exact Eigenvalue Identities):**
If `λ² + λ + 1 = 0`, then `μ = λ - λ² = 2λ + 1` satisfies `μ² = -3` and `μ³ = -3 * μ`. -/
theorem eigen_sq_and_cube {R : Type*} [CommRing R] (lam : R) (hlam : lam ^ 2 + lam + 1 = 0) :
    (lam - lam ^ 2) ^ 2 = -3 ∧ (lam - lam ^ 2) ^ 3 = -3 * (lam - lam ^ 2) := by
  have hsq : (lam - lam ^ 2) ^ 2 = -3 := by
    linear_combination (lam ^ 2 - 3 * lam + 3) * hlam
  refine ⟨hsq, ?_⟩
  calc (lam - lam ^ 2) ^ 3 = (lam - lam ^ 2) ^ 2 * (lam - lam ^ 2) := by ring
    _ = -3 * (lam - lam ^ 2) := by rw [hsq]

/-- **Theorem 3b (Formal Refutation of `τ³ = [-3]`):**
Over any field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`, any `μ` with `μ² = -3` satisfies
`μ³ ≠ -3` (confirming that the true endomorphism identity is `τ² = [-3]`, whereas `τ³ = [-3]τ`). -/
theorem eigen_cube_ne_neg_three {K : Type*} [Field K] (μ : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hsq : μ ^ 2 = -3) :
    μ ^ 3 ≠ -3 := by
  intro hcube
  have hmu3 : μ ^ 3 = -3 * μ := by
    calc μ ^ 3 = μ ^ 2 * μ := by ring
      _ = -3 * μ := by rw [hsq]
  have heq : -3 * μ = -3 := hmu3.symm.trans hcube
  have hmu1 : μ = 1 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr h3)
    simpa using heq
  rw [hmu1] at hsq
  have h4 : (4 : K) = 0 := by linear_combination hsq
  exact ne_zero_four h2 h4

-- ============================================================================
-- Section 4: Uniform `τ`-Orbit Cycle Classification on Prime-Order `E(𝔽_p)`
-- ============================================================================

/-- **Theorem 4a (Uniform `τ`-Orbit Period for Every Nonzero Point):**
On a prime-order cyclic group modeled by `ZMod r` (`[Fact (Nat.Prime r)]`), multiplication
by a nonzero eigenvalue `μ : (ZMod r)ˣ` fixes `0` (orbit size `1`), and for EVERY nonzero
`x : ZMod r`, `μ^k * x = x ↔ μ^k = 1` (hence every nonzero point lies on a cycle of the
exact same length `L = orderOf μ`). -/
theorem tau_orbit_period_uniform {r : ℕ} [Fact (Nat.Prime r)] (μ : (ZMod r)ˣ)
    (x : ZMod r) (hx : x ≠ 0) (k : ℕ) :
    ((μ ^ k : (ZMod r)ˣ) : ZMod r) * x = x ↔ μ ^ k = 1 := by
  constructor
  · intro h
    have hsub : (((μ ^ k : (ZMod r)ˣ) : ZMod r) - 1) * x = 0 := by
      linear_combination h
    have h1 : ((μ ^ k : (ZMod r)ˣ) : ZMod r) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx)
    exact Units.ext h1
  · intro h
    rw [h]
    simp

/-- **Theorem 4b (Lagrange Divisibility `orderOf μ ∣ (r - 1)`):**
For prime `r`, the uniform nonzero `τ`-orbit length `orderOf μ` divides `r - 1`, so the
`r - 1` nonzero points of `E(𝔽_p)` partition into `(r - 1) / orderOf μ` disjoint cycles. -/
theorem tau_orbit_order_dvd_r_sub_one {r : ℕ} [Fact (Nat.Prime r)] (μ : (ZMod r)ˣ) :
    orderOf μ ∣ r - 1 := by
  have hdvd : orderOf μ ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
  have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : Nat.Prime r)]
  rwa [hcard] at hdvd

/-- **Theorem 4c (Exact Relation Between `ord_r(μ)` and `ord_r(-3)`):**
Since `μ² = -3`, `orderOf (μ²) ∣ orderOf μ` and `orderOf μ ∣ 2 * orderOf (μ²)`,
so the `τ`-orbit length `L = orderOf μ` is either `orderOf(-3)` or `2 * orderOf(-3)`. -/
theorem tau_orbit_rel_neg_three {G : Type*} [Group G] (μ : G) :
    orderOf (μ ^ 2) ∣ orderOf μ ∧ orderOf μ ∣ 2 * orderOf (μ ^ 2) := by
  constructor
  · rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  · rw [orderOf_dvd_iff_pow_eq_one, pow_mul, pow_orderOf_eq_one]

end ECDLP.R992.TauTripling
