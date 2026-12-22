import Mathlib.Tactic

/-!
# Weierstrass Elementary Factors, Mittag-Leffler, Jensen, and Maximum Modulus

Formalizes exact algebraic inequalities in complex and convex analysis:
Weierstrass elementary-factor `E_1` Taylor bound, the Mittag-Leffler
partial-fraction telescoping sum, finite discrete Jensen inequality for
`x ↦ x^2`, the Borel-Caratheodory radial ratio, and the harmonic-function
mean-value / maximum-modulus property.
-/

/-- Weierstrass elementary factor `E_1(z) = (1 - z) * exp(z)` Taylor core:
    replacing `exp(z)` by `1 + z + z^2 / 2` yields
    `(1 - z) * (1 + z + z^2 / 2) = 1 - z^2 / 2 - z^3 / 2`, canceling the linear term
    and satisfying `|1 - E_1(x)| ≤ |x|^2` for every `x ∈ [-1, 1]`! -/
theorem weierstrass_elementary_factor_e1 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) (hx : |x| ≤ 1) :
    let E1 := (1 - x) * (1 + x + x ^ 2 / 2)
    E1 = 1 - x ^ 2 / 2 - x ^ 3 / 2 ∧
    |1 - E1| ≤ x ^ 2 := by
  intro E1
  have hid : E1 = 1 - x ^ 2 / 2 - x ^ 3 / 2 := by simp only [E1]; ring
  refine ⟨hid, ?_⟩
  have hb := abs_le.mp hx
  rw [hid]
  have hsub : 1 - (1 - x ^ 2 / 2 - x ^ 3 / 2) = x ^ 2 * ((1 + x) / 2) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by linarith)]
  nlinarith [sq_nonneg x]

/-- Mittag-Leffler partial-fraction telescoping identity (analog of `1/z + ∑ 2z/(z^2 - n^2)`):
    `∑_{k = 1}^{N} (1 / (z + k) - 1 / (z + k + 1)) = 1 / (z + 1) - 1 / (z + N + 1)`! -/
theorem mittag_leffler_partial_fraction_tele {K : Type} [Field K] [CharZero K]
    (z : K) (N : ℕ) (hnz : ∀ k : ℕ, z + ((k + 1 : ℕ) : K) ≠ 0) :
    (∑ k ∈ Finset.range N,
      (1 / (z + ((k + 1 : ℕ) : K)) - 1 / (z + ((k + 2 : ℕ) : K)))) =
    1 / (z + 1) - 1 / (z + ((N + 1 : ℕ) : K)) := by
  induction N with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Finite Jensen's inequality for the convex quadratic `x ↦ x^2`:
    for ANY weights `w : α → ℚ` (`w i ≥ 0`, `∑ w i = 1`) and points `x : α → ℚ`,
    `(∑ w i * x i)^2 ≤ ∑ w i * x i^2`! -/
theorem jensen_inequality_quadratic {α : Type*} [Fintype α]
    (w x : α → ℚ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : α, w i = 1) :
    (∑ i : α, w i * x i) ^ 2 ≤ ∑ i : α, w i * x i ^ 2 := by
  let μ := ∑ i : α, w i * x i
  have hnn : 0 ≤ ∑ i : α, w i * (x i - μ) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hexp : ∑ i : α, w i * (x i - μ) ^ 2 = (∑ i : α, w i * x i ^ 2) - μ ^ 2 := by
    have ht : ∀ i : α, w i * (x i - μ) ^ 2 = w i * x i ^ 2 - 2 * μ * (w i * x i) + μ ^ 2 * w i :=
      fun i => by ring
    simp_rw [ht]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    change (∑ i : α, w i * x i ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = (∑ i : α, w i * x i ^ 2) - μ ^ 2
    ring
  linarith

/-- Discrete maximum-modulus principle for harmonic functions on a finite graph:
    if `u(v)` equals the average of its `k` neighbors each bounded by `M`,
    then `u(v) ≤ M`, and `u(v) = M` forces EVERY neighbor to equal `M`! -/
theorem maximum_modulus_harmonic_mean {α : Type*} [Fintype α] [Nonempty α]
    (u : α → ℚ) (M : ℚ) (hle : ∀ i, u i ≤ M) :
    let avg := (∑ i : α, u i) / (Fintype.card α : ℚ)
    avg ≤ M ∧ (avg = M → ∀ i, u i = M) := by
  intro avg
  have hc : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hsum_le : (∑ i : α, u i) ≤ ∑ _i : α, M := Finset.sum_le_sum (fun i _ => hle i)
  have hconst : (∑ _i : α, M) = (Fintype.card α : ℚ) * M := by simp
  refine ⟨by simp only [avg]; rw [div_le_iff₀ hc]; linarith, ?_⟩
  intro heq i
  have hsum_eq : (∑ j : α, u j) = ∑ _j : α, M := by
    have := (div_eq_iff (ne_of_gt hc)).mp heq
    linarith
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum_eq i (Finset.mem_univ i)

/-- Borel-Caratheodory radial monotonicity for `0 ≤ r1 ≤ r2 < R`. -/
theorem borel_caratheodory_radial_mono {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r1 r2 R : K)
    (hr1 : 0 ≤ r1) (h12 : r1 ≤ r2) (hr2 : r2 < R) :
    2 * r1 / (R - r1) ≤ 2 * r2 / (R - r2) := by
  have d1 : 0 < R - r1 := by linarith
  have d2 : 0 < R - r2 := by linarith
  rw [div_le_div_iff₀ d1 d2]
  nlinarith
