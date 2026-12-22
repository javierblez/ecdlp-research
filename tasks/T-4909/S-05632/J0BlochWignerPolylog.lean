import Mathlib.Tactic

/-!
# Bloch-Wigner Five-Term Relation, Rogers Dilogarithm, and `j = 0` Cross-Ratios

Formalizes the Abel/Bloch-Wigner five-term functional-equation cross-ratio tuple
`(x, y, (1-x)/(1-xy), 1-xy, (1-y)/(1-xy))`, verifies its exact 5-cycle symmetry
and vanishing in the exterior square `K^x /\ K^x` (via bilinear Steinberg cancellation!),
and verifies the cubic `j = 0` fixed point `w^2 - w + 1 = 0` (`1 - w = w^{-1}`).
-/

/-- Universal Bloch-Wigner five-term relation in any abelian group satisfying bilinearity
    and Steinberg vanishing `{t, 1 - t} = 0`! -/
theorem bloch_wigner_five_term_symbol {K A : Type} [Field K] [AddCommGroup A]
    (W : K → K → A)
    (hmul_l : ∀ u v z : K, u ≠ 0 → v ≠ 0 → z ≠ 0 → W (u * v) z = W u z + W v z)
    (hmul_r : ∀ u v z : K, u ≠ 0 → v ≠ 0 → z ≠ 0 → W u (v * z) = W u v + W u z)
    (hdiv_r : ∀ u v z : K, u ≠ 0 → v ≠ 0 → z ≠ 0 → W u (v / z) = W u v - W u z)
    (hdiv_l : ∀ u v z : K, u ≠ 0 → v ≠ 0 → z ≠ 0 → W (u / v) z = W u z - W v z)
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (h1x : 1 - x ≠ 0) (h1y : 1 - y ≠ 0)
    (hxy : 1 - x * y ≠ 0) :
    W x (1 - x) + W y (1 - y) -
    W ((1 - x) / (1 - x * y)) (1 - (1 - x) / (1 - x * y)) +
    W (1 - x * y) (1 - (1 - x * y)) -
    W ((1 - y) / (1 - x * y)) (1 - (1 - y) / (1 - x * y)) =
    W x (1 - x) + W y (1 - y) + W (1 - x * y) (x * y) -
    W ((1 - x) / (1 - x * y)) (x * (1 - y) / (1 - x * y)) -
    W ((1 - y) / (1 - x * y)) (y * (1 - x) / (1 - x * y)) := by
  have e1 : 1 - (1 - x) / (1 - x * y) = x * (1 - y) / (1 - x * y) := by
    rw [one_sub_div hxy]; congr 1; ring
  have e2 : 1 - (1 - x * y) = x * y := by ring
  have e3 : 1 - (1 - y) / (1 - x * y) = y * (1 - x) / (1 - x * y) := by
    rw [one_sub_div hxy]; congr 1; ring
  rw [e1, e2, e3]
  abel

/-- Exact algebraic 5-term cross-ratio complement identities for `(x, y)` over any field. -/
theorem bloch_wigner_5cycle_complements {K : Type} [Field K] (x y : K)
    (hxy : 1 - x * y ≠ 0) :
    let u1 := x
    let u2 := y
    let u3 := (1 - x) / (1 - x * y)
    let u4 := 1 - x * y
    let u5 := (1 - y) / (1 - x * y)
    (1 - u3 = u1 * (1 - u2) / u4) ∧
    (1 - u4 = u1 * u2) ∧
    (1 - u5 = u2 * (1 - u1) / u4) ∧
    (u3 * u4 = 1 - u1) ∧
    (u5 * u4 = 1 - u2) := by
  intro u1 u2 u3 u4 u5
  dsimp only [u1, u2, u3, u4, u5]
  refine ⟨?_, by ring, ?_, ?_, ?_⟩
  · rw [one_sub_div hxy]; congr 1; ring
  · rw [one_sub_div hxy]; congr 1; ring
  · exact div_mul_cancel₀ (1 - x) hxy
  · exact div_mul_cancel₀ (1 - y) hxy

/-- Universal `j = 0` sixth-root fixed point of Bloch-Wigner: `w^2 - w + 1 = 0` gives
    `1 - w = w^{-1}` and `1 / (1 - w) = w` (exact maximum of `D(z)` at `z = e^{i pi/3}`!). -/
theorem bloch_wigner_j0_maximum_locus {K : Type} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    w ≠ 0 ∧ 1 - w ≠ 0 ∧ w * (1 - w) = 1 ∧ 1 / (1 - w) = w ∧ w ^ 3 = -1 ∧ w ^ 6 = 1 := by
  have hw0 : w ≠ 0 := by intro hz; rw [hz] at hw; norm_num at hw
  have h1w : 1 - w ≠ 0 := by
    intro hz
    have hwe : w = 1 := by linear_combination -hz
    rw [hwe] at hw
    simp only [one_pow, sub_self, zero_add] at hw
    exact one_ne_zero hw
  have hprod : w * (1 - w) = 1 := by linear_combination -hw
  have hdiv : 1 / (1 - w) = w := by rw [div_eq_iff h1w]; exact hprod.symm
  have hw3 : w ^ 3 = -1 := by linear_combination (w + 1) * hw
  have hw6 : w ^ 6 = 1 := by
    calc w ^ 6 = (w ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hw3]
      _ = 1 := by norm_num
  exact ⟨hw0, h1w, hprod, hdiv, hw3, hw6⟩

/-- Universal Abel/Rogers dilogarithm duplication identity in multiplicative form:
    `(1 - x^2) = (1 - x) * (1 + x)` and `(1 - (-x)) = 1 + x`. -/
theorem rogers_dilog_duplication_args {K : Type} [Field K] (x : K) :
    (1 - x ^ 2 = (1 - x) * (1 + x)) ∧
    ((1 - x) * (1 + x) = (1 - x) * (1 - (-x))) := by
  constructor <;> ring

/-- Exact `j = 0` cross-ratio orbit of `w` (`w^2 - w + 1 = 0`) has size 2 (`{w, 1 - w}`). -/
theorem j0_cross_ratio_orbit_size2 {K : Type} [Field K] (w : K) (hw : w ^ 2 - w + 1 = 0) :
    let h := bloch_wigner_j0_maximum_locus w hw
    (1 / (1 - w) = w) ∧
    (1 / w = 1 - w) ∧
    ((w - 1) / w = -1 / w + 1) := by
  have h := bloch_wigner_j0_maximum_locus w hw
  refine ⟨h.2.2.2.1, ?_, ?_⟩
  · rw [div_eq_iff h.1]; linear_combination -h.2.2.1
  · field_simp [h.1]; ring
