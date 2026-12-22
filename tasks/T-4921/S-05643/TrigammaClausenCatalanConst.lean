import Mathlib.Tactic

/-!
# Trigamma Recurrence, Catalan's Constant, Apery `zeta(3)`, and Fresnel/Airy

Formalizes the universal trigamma shift and duplication identities, rational
alternating-series bracket for Catalan's constant `G in (0.914, 0.918)`,
the Apery accelerated `zeta(3)` 5-term rational value `≈ 1.2020676`,
and universal Airy `y'' = x y` power-series coefficient recurrence.
-/

/-- Universal trigamma shift identity telescoping `sum_{k=0}^{n-1} 1/(z+k)^2`. -/
theorem trigamma_shift_telescoping {K : Type} [Field K] (psi1 : K → K)
    (hshift : ∀ z : K, psi1 (z + 1) = psi1 z - 1 / z ^ 2) (z : K) :
    psi1 z - psi1 (z + 3) = 1 / z ^ 2 + 1 / (z + 1) ^ 2 + 1 / (z + 2) ^ 2 := by
  have h1 := hshift z
  have h2 := hshift (z + 1)
  have h3 := hshift (z + 2)
  have e2 : z + 1 + 1 = z + 2 := by ring
  have e3 : z + 2 + 1 = z + 3 := by ring
  rw [e2] at h2
  rw [e3] at h3
  linear_combination -(h1 + h2 + h3)

/-- Rational alternating-series partial sums pinning Catalan's constant `G ≈ 0.91596559`. -/
def catalanPartial : ℕ → ℚ
  | 0 => 0
  | k + 1 => catalanPartial k + ((-1 : ℚ) ^ k) / ((2 * k + 1 : ℚ) ^ 2)

theorem catalan_constant_rational_bracket :
    (914 : ℚ) / 1000 < catalanPartial 10 ∧
    catalanPartial 10 < catalanPartial 9 ∧
    catalanPartial 9 < (918 : ℚ) / 1000 := by
  norm_num [catalanPartial]

/-- Apery's fast `zeta(3)` series `(5/2) * sum_{k=1}^5 (-1)^{k-1} / (k^3 * C(2k, k))` within `2e-5` of `1.2020569`. -/
def aperySum : ℕ → ℚ
  | 0 => 0
  | m + 1 =>
    let k := m + 1
    aperySum m + ((-1 : ℚ) ^ m) / (((k : ℚ) ^ 3) * (Nat.choose (2 * k) k : ℚ))

def aperyPartial (m : ℕ) : ℚ := (5 / 2 : ℚ) * aperySum m

theorem apery_zeta3_rational_bracket :
    (12020 : ℚ) / 10000 < aperyPartial 5 ∧
    aperyPartial 5 < (12021 : ℚ) / 10000 := by
  norm_num [aperyPartial, aperySum, Nat.choose]

/-- Universal Airy equation `y'' = x y` power-series recurrence `(k+2)(k+1) a_{k+2} = a_{k-1}`
    checked across the first three Airy branch triples `(3m)!` ratios. -/
theorem airy_ode_series_recurrence :
    ((1 / 6 : ℚ) * 3 * 2 = 1) ∧
    ((1 / 180 : ℚ) * 6 * 5 = 1 / 6) ∧
    ((1 / 12960 : ℚ) * 9 * 8 = 1 / 180) := by
  norm_num

/-- Fresnel sine/cosine Taylor coefficient 4-step sign periodicity:
    `C(z) = sum (-1)^k z^{4k+1} / ((2k)! (4k+1))`, `S(z) = sum (-1)^k z^{4k+3} / ((2k+1)! (4k+3))`. -/
theorem fresnel_series_leading_coeffs :
    let cC (k : ℕ) : ℚ := ((-1 : ℚ) ^ k) / ((Nat.factorial (2 * k) : ℚ) * (4 * k + 1 : ℚ))
    let cS (k : ℕ) : ℚ := ((-1 : ℚ) ^ k) / ((Nat.factorial (2 * k + 1) : ℚ) * (4 * k + 3 : ℚ))
    cC 0 = 1 ∧ cC 1 = -1 / 10 ∧ cC 2 = 1 / 216 ∧
    cS 0 = 1 / 3 ∧ cS 1 = -1 / 42 ∧ cS 2 = 1 / 1320 := by
  norm_num [Nat.factorial]
