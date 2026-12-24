import Mathlib

open WeierstrassCurve
open scoped Classical

namespace ShortCurveEvenSubgroup

/-- Generic short Weierstrass curve `y² = x³ + a x + b`. -/
def shortCurveGen (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

lemma shortCurveGen_negY {F : Type*} [Field F] (a b x y : F) :
    Affine.negY (shortCurveGen F a b) x y = -y := by
  simp [shortCurveGen, Affine.negY]

/-- In odd characteristic, a nonsingular affine point is two-torsion iff its
`y`-coordinate is zero. -/
theorem two_nsmul_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    (a b : F) (h2 : (2 : F) ≠ 0)
    (P : Affine.Point (shortCurveGen F a b)) :
    (2 : ℕ) • P = 0 ↔
      P = 0 ∨ ∃ (x y : F) (h : Affine.Nonsingular (shortCurveGen F a b) x y),
        P = Affine.Point.some x y h ∧ y = 0 := by
  rw [two_nsmul, ← eq_neg_iff_add_eq_zero]
  cases P with
  | zero =>
      constructor
      · intro _
        exact Or.inl rfl
      · intro _
        rfl
  | some x y h =>
      constructor
      · intro hEq
        right
        refine ⟨x, y, h, rfl, ?_⟩
        have h' : y = Affine.negY (shortCurveGen F a b) x y :=
          (Affine.Point.some.inj hEq).2
        rw [shortCurveGen_negY] at h'
        have h2y : (2 : F) * y = 0 := by linear_combination h'
        exact (mul_eq_zero.mp h2y).resolve_left h2
      · rintro (hP | ⟨x', y', h', hPeq, hy0⟩)
        · exact absurd hP (Affine.Point.some_ne_zero h)
        · have hpair := Affine.Point.some.inj hPeq
          have hy : y = 0 := hpair.2.trans hy0
          rw [Affine.Point.neg_some]
          rw [Affine.Point.some.injEq]
          constructor
          · rfl
          · rw [shortCurveGen_negY, hy]
            ring

/-- Every finite additive commutative group of even cardinality contains a
nonzero element killed by `2`. -/
theorem exists_nonzero_two_torsion_of_even_card {H : Type*} [AddCommGroup H]
    [Fintype H] (heven : Even (Fintype.card H)) :
    ∃ x : H, x ≠ 0 ∧ (2 : ℕ) • x = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hcard : Fintype.card (Multiplicative H) = Fintype.card H :=
    Fintype.card_congr (Multiplicative.ofAdd (α := H))
  have hdvd : 2 ∣ Fintype.card (Multiplicative H) := by
    rw [hcard]
    exact even_iff_two_dvd.mp heven
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := Multiplicative H) 2 hdvd
  refine ⟨Multiplicative.toAdd x, ?_, ?_⟩
  · intro hzero
    have hx0 : x = 1 := by
      have h' := congrArg Multiplicative.ofAdd hzero
      simpa using h'
    rw [hx0] at hx
    norm_num at hx
  · have hpow : x ^ 2 = 1 := by
      have := pow_orderOf_eq_one x
      rwa [hx] at this
    have h' := congrArg Multiplicative.toAdd hpow
    simpa [pow_two, two_nsmul] using h'

/-- A finite subgroup of a short Weierstrass point group over a finite field
of odd characteristic has even cardinality only if it contains a nonzero
affine point with `y = 0`. -/
theorem even_subgroup_has_affine_two_torsion {F : Type*} [Field F] [DecidableEq F]
    (a b : F) (h2 : (2 : F) ≠ 0)
    (H : AddSubgroup (Affine.Point (shortCurveGen F a b))) [Fintype H]
    (heven : Even (Fintype.card H)) :
    ∃ (x y : F) (h : Affine.Nonsingular (shortCurveGen F a b) x y),
      (Affine.Point.some x y h : Affine.Point (shortCurveGen F a b)) ∈ H ∧ y = 0 := by
  obtain ⟨P, hPne, hP2⟩ := exists_nonzero_two_torsion_of_even_card (H := H) heven
  have hPt : (2 : ℕ) • (P : Affine.Point (shortCurveGen F a b)) = 0 := by
    simpa using congrArg Subtype.val hP2
  have hc := (two_nsmul_eq_zero_iff a b h2
    (P : Affine.Point (shortCurveGen F a b))).mp hPt
  rcases hc with h0 | ⟨x, y, hns, hPeq, hy0⟩
  · have hP0 : P = 0 := Subtype.ext h0
    exact absurd hP0 hPne
  · refine ⟨x, y, hns, ?_, hy0⟩
    rw [← hPeq]
    exact P.2

end ShortCurveEvenSubgroup
