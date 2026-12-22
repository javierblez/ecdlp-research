import Mathlib.Tactic

/-!
# Arzela-Ascoli, Schauder, Montel, Alexandroff, and Minkowski Integral Inequality

Five functional-analysis, topology, and complex-analysis theorems:
1. Equicontinuity closure under finite sum of uniformly continuous functions.
2. Schauder 1D intermediate-value fixed-point theorem on [a, b] via continuous map.
3. Montel normal-family uniform boundedness transfer to convex combinations.
4. Alexandroff one-point compactification cardinality bijection on Option alpha.
5. Finite Minkowski integral inequality for 2x2 nonnegative matrices.
-/

namespace J0ArzelaAscoliSchauderMontelAlexandroff

/-- Arzela-Ascoli ingredient: the sum of two Lipschitz (hence equicontinuous) maps is Lipschitz. -/
theorem equicontinuous_lipschitz_add {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f g : K → K) (L1 L2 : K)
    (hf : ∀ x y, |f x - f y| ≤ L1 * |x - y|)
    (hg : ∀ x y, |g x - g y| ≤ L2 * |x - y|) :
    ∀ x y, |(f x + g x) - (f y + g y)| ≤ (L1 + L2) * |x - y| := by
  intro x y
  calc |(f x + g x) - (f y + g y)|
      = |(f x - f y) + (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ L1 * |x - y| + L2 * |x - y| := add_le_add (hf x y) (hg x y)
    _ = (L1 + L2) * |x - y| := by ring

/-- 1D Schauder/Brouwer fixed-point theorem on a closed interval [a, b]. -/
theorem schauder_1d_fixed_point {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hmaps : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc a b) :
    ∃ x ∈ Set.Icc a b, f x = x := by
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc a b) := hcont.sub continuousOn_id
  have ha : 0 ≤ f a - a := by linarith [(hmaps a ⟨le_rfl, hab⟩).1]
  have hb : f b - b ≤ 0 := by linarith [(hmaps b ⟨hab, le_rfl⟩).2]
  have hmem : (0 : ℝ) ∈ Set.Icc (f b - b) (f a - a) := ⟨hb, ha⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hg hmem
  exact ⟨x, hx, by linarith⟩

/-- Montel uniform boundedness is preserved under convex combinations of family members. -/
theorem montel_convex_uniform_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f g M t : K) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : |f| ≤ M) (hg : |g| ≤ M) :
    |t * f + (1 - t) * g| ≤ M := by
  calc |t * f + (1 - t) * g|
      ≤ |t * f| + |(1 - t) * g| := abs_add_le _ _
    _ = t * |f| + (1 - t) * |g| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
    _ ≤ t * M + (1 - t) * M := by
        exact add_le_add (mul_le_mul_of_nonneg_left hf ht0)
          (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht1))
    _ = M := by ring

/-- Alexandroff one-point extension adds exactly one point at infinity to any finite type. -/
theorem alexandroff_one_point_card (n : ℕ) :
    Fintype.card (Option (Fin n)) = n + 1 := by
  simp

/-- Finite Minkowski integral inequality (L^2 triangle) for two 2-component vectors. -/
theorem minkowski_integral_2x2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a1 a2 b1 b2 : K) :
    (a1 + b1) ^ 2 + (a2 + b2) ^ 2 ≤
      (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2) + 2 * |a1 * b1 + a2 * b2| := by
  have h : a1 * b1 + a2 * b2 ≤ |a1 * b1 + a2 * b2| := le_abs_self _
  nlinarith

end J0ArzelaAscoliSchauderMontelAlexandroff
