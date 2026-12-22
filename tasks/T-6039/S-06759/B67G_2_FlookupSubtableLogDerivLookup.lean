import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

namespace B67G_2

def vanish {ι F : Type*} [CommRing F] (S : Finset ι) (t : ι → F) (x : F) : F :=
  ∏ j ∈ S, (x - t j)

def vanishDeriv {ι F : Type*} [DecidableEq ι] [CommRing F] (S : Finset ι) (t : ι → F) (x : F) : F :=
  ∑ i ∈ S, ∏ j ∈ S.erase i, (x - t j)

/-- `Flookup` (Gabizon-Khovratovich 2022) Vanishing-Polynomial Subtable Lookup, Formal Logarithmic-Derivative
    Splitting, Barycentric Node Factorization & Bilinear Pairing Verification Theorem. -/
theorem flookup_subtable_log_deriv_lookup
    {ι κ F G1 G2 GT : Type*} [DecidableEq ι] [Field F]
    [AddCommGroup G1] [Module F G1] [AddCommGroup G2] [Module F G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (hbilin : ∀ (a b : F) (P : G1) (Q : G2), e (a • P) (b • Q) = e ((a * b) • P) Q)
    (T I : Finset ι) (hsub : I ⊆ T) (t : ι → F) :
    (∀ x : F, vanish T t x = vanish I t x * vanish (T \ I) t x) ∧
    (∀ (S : Finset ι) (x : F), (∀ j ∈ S, x - t j ≠ 0) →
      vanishDeriv S t x = vanish S t x * ∑ i ∈ S, (x - t i)⁻¹) ∧
    (∀ x : F, (∀ j ∈ T, x - t j ≠ 0) →
      vanishDeriv T t x / vanish T t x =
        vanishDeriv I t x / vanish I t x + vanishDeriv (T \ I) t x / vanish (T \ I) t x) ∧
    (∀ i ∈ I,
      vanishDeriv T t (t i) = ∏ j ∈ T.erase i, (t i - t j) ∧
      vanishDeriv T t (t i) = vanishDeriv I t (t i) * vanish (T \ I) t (t i)) ∧
    (∀ (P1 : G1) (P2 : G2) (τ r : F) (Q : Finset κ) (f : κ → F) (m : ι → F),
      (∀ j ∈ T, τ - t j ≠ 0) →
      (∑ k ∈ Q, (τ - f k)⁻¹ = ∑ i ∈ I, m i * (τ - t i)⁻¹) →
      e (vanish I t τ • P1) (vanish (T \ I) t τ • P2) = e (vanish T t τ • P1) P2 ∧
      e ((r * vanish I t τ) • P1) (vanish (T \ I) t τ • P2) = e (vanish T t τ • P1) (r • P2) ∧
      e (vanishDeriv I t τ • P1) P2 = e (vanish I t τ • P1) ((∑ i ∈ I, (τ - t i)⁻¹) • P2) ∧
      e (vanish I t τ • P1) ((∑ k ∈ Q, (τ - f k)⁻¹) • P2) =
        e ((∑ i ∈ I, m i * ∏ j ∈ I.erase i, (τ - t j)) • P1) P2) := by
  have hfac : ∀ x : F, vanish T t x = vanish I t x * vanish (T \ I) t x := fun x => by
    unfold vanish
    have hunion : I ∪ (T \ I) = T := Finset.union_sdiff_of_subset hsub
    conv_lhs => rw [← hunion]
    exact Finset.prod_union Finset.disjoint_sdiff
  have hlog : ∀ (S : Finset ι) (x : F), (∀ j ∈ S, x - t j ≠ 0) →
      vanishDeriv S t x = vanish S t x * ∑ i ∈ S, (x - t i)⁻¹ := by
    intro S x hne
    unfold vanishDeriv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    unfold vanish
    rw [← Finset.mul_prod_erase S (fun j => x - t j) hi]
    have hxi : x - t i ≠ 0 := hne i hi
    calc ∏ j ∈ S.erase i, (x - t j)
        = (x - t i) * (x - t i)⁻¹ * ∏ j ∈ S.erase i, (x - t j) := by rw [mul_inv_cancel₀ hxi, one_mul]
      _ = (x - t i) * (∏ j ∈ S.erase i, (x - t j)) * (x - t i)⁻¹ := by ring
  have hvan_ne : ∀ (S : Finset ι) (x : F), (∀ j ∈ S, x - t j ≠ 0) → vanish S t x ≠ 0 := by
    intro S x hne
    unfold vanish
    exact Finset.prod_ne_zero_iff.mpr hne
  have hsplit : ∀ x : F, (∀ j ∈ T, x - t j ≠ 0) →
      vanishDeriv T t x / vanish T t x =
        vanishDeriv I t x / vanish I t x + vanishDeriv (T \ I) t x / vanish (T \ I) t x := by
    intro x hneT
    have hneI : ∀ j ∈ I, x - t j ≠ 0 := fun j hj => hneT j (hsub hj)
    have hneC : ∀ j ∈ T \ I, x - t j ≠ 0 := fun j hj => hneT j (Finset.sdiff_subset hj)
    rw [hlog T x hneT, hlog I x hneI, hlog (T \ I) x hneC]
    rw [mul_div_cancel_left₀ _ (hvan_ne T x hneT),
        mul_div_cancel_left₀ _ (hvan_ne I x hneI),
        mul_div_cancel_left₀ _ (hvan_ne (T \ I) x hneC)]
    have hunion : I ∪ (T \ I) = T := Finset.union_sdiff_of_subset hsub
    conv_lhs => rw [← hunion]
    exact Finset.sum_union Finset.disjoint_sdiff
  have heval_node : ∀ (S : Finset ι) (i : ι), i ∈ S →
      vanishDeriv S t (t i) = ∏ j ∈ S.erase i, (t i - t j) := by
    intro S i hi
    unfold vanishDeriv
    rw [← Finset.add_sum_erase S (fun k => ∏ j ∈ S.erase k, (t i - t j)) hi]
    have hrest : ∑ k ∈ S.erase i, ∏ j ∈ S.erase k, (t i - t j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hi_mem : i ∈ S.erase k := Finset.mem_erase.mpr ⟨hki.symm, hi⟩
      exact Finset.prod_eq_zero hi_mem (sub_self (t i))
    rw [hrest, add_zero]
  have hbary : ∀ i ∈ I,
      vanishDeriv T t (t i) = ∏ j ∈ T.erase i, (t i - t j) ∧
      vanishDeriv T t (t i) = vanishDeriv I t (t i) * vanish (T \ I) t (t i) := by
    intro i hi
    have hiT : i ∈ T := hsub hi
    have h1 := heval_node T i hiT
    have h2 := heval_node I i hi
    refine ⟨h1, ?_⟩
    rw [h1, h2]
    unfold vanish
    have herase : T.erase i = (I.erase i) ∪ (T \ I) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hne, hjT⟩
        by_cases hjI : j ∈ I
        · exact Or.inl ⟨hne, hjI⟩
        · exact Or.inr ⟨hjT, hjI⟩
      · rintro (⟨hne, hjI⟩ | ⟨hjT, hjI⟩)
        · exact ⟨hne, hsub hjI⟩
        · exact ⟨fun hji => hjI (hji ▸ hi), hjT⟩
    have hdisj : Disjoint (I.erase i) (T \ I) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_erase.mp hj1).2
    rw [herase, Finset.prod_union hdisj]
  refine ⟨hfac, hlog, hsplit, hbary, ?_⟩
  intro P1 P2 τ r Q f m hneT hlookup
  have hneI : ∀ j ∈ I, τ - t j ≠ 0 := fun j hj => hneT j (hsub hj)
  have hbilin1 : ∀ (a b : F), e (a • P1) (b • P2) = e ((a * b) • P1) P2 := fun a b => hbilin a b P1 P2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbilin1, ← hfac τ]
  · rw [hbilin1, hbilin1, hfac τ]
    congr 1; congr 1; ring
  · rw [hbilin1, ← hlog I τ hneI]
  · rw [hbilin1, hlookup, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    unfold vanish
    rw [← Finset.mul_prod_erase I (fun j => τ - t j) hi]
    have hti : τ - t i ≠ 0 := hneI i hi
    calc (τ - t i) * (∏ j ∈ I.erase i, (τ - t j)) * (m i * (τ - t i)⁻¹)
        = m i * ((τ - t i) * (τ - t i)⁻¹) * ∏ j ∈ I.erase i, (τ - t j) := by ring
      _ = m i * ∏ j ∈ I.erase i, (τ - t j) := by rw [mul_inv_cancel₀ hti, mul_one]

end B67G_2
