import Mathlib.Tactic

/-!
# Alexandroff Compactification, Schauder 1D Fixed Point, Montel, and Equicontinuity

Five topology, functional-analysis, and complex-analysis theorems:
1. Alexandroff one-point extension cardinality card(Option (Fin n)) = n + 1.
2. Alexandroff inclusion injectivity and non-surjectivity onto infinity.
3. 1D Schauder fixed-point theorem on closed interval [a, b] via IVT.
4. Montel normal-family uniform bound preservation under convex averages.
5. Arzela-Ascoli equicontinuity closure under scalar multiplication of Lipschitz maps.
-/

namespace AlexandroffCompactificationMinkowski

/-- Alexandroff one-point compactification adds exactly one point to Fin n. -/
theorem alexandroff_finite_card (n : ℕ) :
    Fintype.card (Option (Fin n)) = n + 1 := by
  simp

/-- Finite points inject into the one-point compactification and never hit none (infinity). -/
theorem alexandroff_embedding_injective {α : Type*} (x y : α) :
    (Option.some x = Option.some y ↔ x = y) ∧ (Option.some x ≠ (Option.none : Option α)) :=
  ⟨by simp, Option.some_ne_none x⟩

/-- 1D Schauder/Brouwer fixed point on [a, b] for any continuous self-map. -/
theorem schauder_fixed_point_1d {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hmaps : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc a b) :
    ∃ x ∈ Set.Icc a b, f x = x := by
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc a b) := hcont.sub continuousOn_id
  have ha : 0 ≤ f a - a := by linarith [(hmaps a ⟨le_rfl, hab⟩).1]
  have hb : f b - b ≤ 0 := by linarith [(hmaps b ⟨hab, le_rfl⟩).2]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hg ⟨hb, ha⟩
  exact ⟨x, hx, by linarith⟩

/-- Montel uniform boundedness is closed under convex combinations. -/
theorem montel_uniform_convex_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f g M t : K) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : |f| ≤ M) (hg : |g| ≤ M) :
    |t * f + (1 - t) * g| ≤ M := by
  calc |t * f + (1 - t) * g|
      ≤ |t * f| + |(1 - t) * g| := abs_add_le _ _
    _ = t * |f| + (1 - t) * |g| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
    _ ≤ t * M + (1 - t) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hf ht0)
          (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht1))
    _ = M := by ring

/-- Scalar scaling of a Lipschitz equicontinuous map multiplies its constant by |c|. -/
theorem lipschitz_scalar_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f : K → K) (c L : K)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    ∀ x y, |c * f x - c * f y| ≤ (|c| * L) * |x - y| := by
  intro x y
  calc |c * f x - c * f y|
      = |c * (f x - f y)| := by ring_nf
    _ = |c| * |f x - f y| := abs_mul c _
    _ ≤ |c| * (L * |x - y|) := mul_le_mul_of_nonneg_left (hf x y) (abs_nonneg c)
    _ = (|c| * L) * |x - y| := by ring

end AlexandroffCompactificationMinkowski
