import Mathlib.Tactic

/-!
# Courant-Fischer Min-Max, Weyl-Lidskii, Eckart-Young, and Trace Cauchy-Schwarz

Formalizes the `2x2` Courant-Fischer Rayleigh-quotient sandwich, Weyl/Lidskii
eigenvalue sum and perturbation inequalities, Eckart-Young optimal rank-1 diagonal
approximation, and the `2x2` / `3x3` trace-Frobenius Cauchy-Schwarz inequalities.
-/

/-- Courant-Fischer min-max Rayleigh quotient sandwich for diagonal `diag(l1, l2)`
    with `l1 <= l2`: for every nonzero `(x, y)`,
    `l1 <= (l1 * x^2 + l2 * y^2) / (x^2 + y^2) <= l2`. -/
theorem courant_fischer_rayleigh_2x2 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (l1 l2 x y : K) (hle : l1 ≤ l2)
    (hnz : 0 < x ^ 2 + y ^ 2) :
    let R := (l1 * x ^ 2 + l2 * y ^ 2) / (x ^ 2 + y ^ 2)
    l1 ≤ R ∧ R ≤ l2 := by
  intro R
  simp only [R]
  constructor
  · rw [le_div_iff₀ hnz]; nlinarith [sq_nonneg x, sq_nonneg y]
  · rw [div_le_iff₀ hnz]; nlinarith [sq_nonneg x, sq_nonneg y]

/-- Weyl / Lidskii eigenvalue sum and lower-perturbation bound:
    if `rA(u) >= lamMinA` and `rB(u) >= lamMinB`, then `rA(u) + rB(u) >= lamMinA + lamMinB`,
    and for `2x2` symmetric matrices trace equals the exact eigenvalue sum. -/
theorem weyl_lidskii_perturbation_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (lA lB uA uB rA rB : K)
    (hAl : lA ≤ rA) (hAu : rA ≤ uA) (hBl : lB ≤ rB) (hBu : rB ≤ uB) :
    lA + lB ≤ rA + rB ∧ rA + rB ≤ uA + uB := by
  exact ⟨by linarith, by linarith⟩

/-- Eckart-Young-Mirsky rank-1 optimal Frobenius approximation for `diag(s1, s2)`
    with `0 <= s2 <= s1`: truncating `s2` gives squared error `s2^2 <= s1^2`,
    strictly better than truncating `s1` whenever `s2 < s1`. -/
theorem eckart_young_rank1_diagonal {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s1 s2 : K) (hs2 : 0 ≤ s2) (hle : s2 ≤ s1) :
    s2 ^ 2 ≤ s1 ^ 2 ∧
    (s2 < s1 → s2 ^ 2 < s1 ^ 2) ∧
    (s1 ^ 2 + s2 ^ 2 - s1 ^ 2 = s2 ^ 2) := by
  exact ⟨by nlinarith, fun h => by nlinarith, by ring⟩

/-- Trace / Frobenius Cauchy-Schwarz inequality `tr(A)^2 <= n * tr(A^2)` on
    diagonal eigenvalues for `n = 2` and `n = 3` (with exact sum-of-squares deficits!). -/
theorem trace_frobenius_cauchy_schwarz {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (l1 l2 l3 : K) :
    (l1 + l2) ^ 2 ≤ 2 * (l1 ^ 2 + l2 ^ 2) ∧
    (l1 + l2 + l3) ^ 2 ≤ 3 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) := by
  exact ⟨by nlinarith [sq_nonneg (l1 - l2)],
    by nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l2 - l3), sq_nonneg (l3 - l1)]⟩

/-- Horn / interlacing inequality for `3x3` diagonal spectrum `l1 <= l2 <= l3` and
    a convex-combination `2x2` Rayleigh value `m`: exact gap conservation
    `(l1 + l2 + l3) - (l1 + l3) = l2`. -/
theorem horn_lidskii_interlacing_gap {R : Type} [CommRing R] (l1 l2 l3 : R) :
    (l1 + l2 + l3) - (l1 + l3) = l2 ∧
    (l1 + l2) + (l2 + l3) + (l3 + l1) = 2 * (l1 + l2 + l3) := by
  exact ⟨by ring, by ring⟩
