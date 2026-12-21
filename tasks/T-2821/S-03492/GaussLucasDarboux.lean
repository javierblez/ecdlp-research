import Mathlib

/-!
# Gauss-Lucas Theorem (1836/1874) & Darboux's Intermediate Value Theorem for Derivatives (1875)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `gauss_lucas_theorem`: **Gauss-Lucas Theorem (1836/1874)** proved 100% from scratch for every
   non-constant complex polynomial `P : ℂ[X]`: every root `z` of the formal derivative `P.derivative`
   lies in the real convex hull `convexHull ℝ {r : ℂ | P.IsRoot r}` of the roots of `P`
   (proved via algebraic factorization into linear factors over `ℂ` and the logarithmic derivative
   `P'(z) / P(z) = ∑ 1 / (z - r_i)`).
2. `darboux_derivative_ivt`: **Darboux's Theorem (1875)** — if `f : ℝ → ℝ` has derivative `f'` on
   `[a, b]` (`a ≤ b`), then `f'` satisfies the intermediate value property on `[a, b]` (even when `f'`
   is NOT continuous!), i.e. every value between `f' a` and `f' b` is attained by `f'` on `[a, b]`.
-/

namespace GaussLucasDarboux

open Polynomial Finset

/-- Clean list-based logarithmic derivative identity for a product of linear factors `∏ (X - r_i)`. -/
private lemma eval_derivative_list_prod :
    ∀ (L : List ℂ) (z : ℂ), (∀ r ∈ L, z ≠ r) →
      Polynomial.eval z (Polynomial.derivative (L.map (fun r => Polynomial.X - Polynomial.C r)).prod) =
        Polynomial.eval z (L.map (fun r => Polynomial.X - Polynomial.C r)).prod *
          (L.map (fun r => (z - r)⁻¹)).sum := by
  intro L
  induction L with
  | nil =>
    intro z _
    simp
  | cons a t ih =>
    intro z hne
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (hne a List.mem_cons_self)
    have ht_ne : ∀ r ∈ t, z ≠ r := fun r hr => hne r (List.mem_cons_of_mem a hr)
    let Qt : ℂ[X] := (t.map (fun r => Polynomial.X - Polynomial.C r)).prod
    have hprod_eq : ((a :: t).map (fun r => Polynomial.X - Polynomial.C r)).prod =
        (Polynomial.X - Polynomial.C a) * Qt := by
      simp [Qt]
    rw [hprod_eq, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, List.map_cons, List.sum_cons]
    rw [ih z ht_ne]
    field_simp [hza]
    ring

/-- **Gauss-Lucas Theorem (1836/1874)** (proved 100% from scratch):
    For every non-constant complex polynomial `P : ℂ[X]` (`0 < P.natDegree`), every root `z : ℂ`
    of `P.derivative` lies in `convexHull ℝ {r : ℂ | P.IsRoot r}`. -/
theorem gauss_lucas_theorem (P : ℂ[X]) (hdeg : 0 < P.natDegree) (z : ℂ)
    (hz : (Polynomial.derivative P).IsRoot z) :
    z ∈ convexHull ℝ {r : ℂ | P.IsRoot r} := by
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  -- If z is already a root of P, it trivially lies in convexHull ℝ {r | P.IsRoot r}
  by_cases hz_root : P.IsRoot z
  · exact subset_convexHull ℝ _ hz_root
  · -- Factor P = C(leadingCoeff P) * ∏_{r ∈ P.roots} (X - C r)
    have hsplits : P.Splits := IsAlgClosed.splits P
    let L : List ℂ := P.roots.toList
    have hL_ne : L ≠ [] := by
      intro hempty
      have hcard0 : P.roots.card = 0 := by
        have h1 : L.length = P.roots.card := Multiset.length_toList P.roots
        rw [hempty, List.length_nil] at h1
        exact h1.symm
      have hdeg_eq : P.roots.card = P.natDegree := hsplits.natDegree_eq_card_roots.symm
      omega
    have hP_fact : P = Polynomial.C P.leadingCoeff * (L.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
      have h1 := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplits.natDegree_eq_card_roots.symm).symm
      have h2 : (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod =
          (L.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
        have hcoe : (L : Multiset ℂ) = P.roots := Multiset.coe_toList P.roots
        rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
      rw [← h2]
      exact h1
    have hL_roots : ∀ r ∈ L, P.IsRoot r := by
      intro r hr
      have hr_m : r ∈ P.roots := Multiset.mem_toList.mp hr
      exact (Polynomial.mem_roots hP_ne).mp hr_m
    have hzne : ∀ r ∈ L, z ≠ r := by
      intro r hr heq
      subst heq
      exact hz_root (hL_roots z hr)
    -- Differentiate P = C(lc) * prod_L and evaluate at z
    have hsum_inv : (L.map (fun r => (z - r)⁻¹)).sum = 0 := by
      have hderiv : Polynomial.derivative P =
          Polynomial.C P.leadingCoeff *
            Polynomial.derivative (L.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
        conv_lhs => rw [hP_fact]
        rw [Polynomial.derivative_C_mul]
      have hev0 : Polynomial.eval z (Polynomial.derivative P) = 0 := hz
      rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, eval_derivative_list_prod L z hzne] at hev0
      have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      have hprod_ne : Polynomial.eval z (L.map (fun r => Polynomial.X - Polynomial.C r)).prod ≠ 0 := by
        intro h0
        apply hz_root
        rw [Polynomial.IsRoot.def, hP_fact, Polynomial.eval_mul, h0, mul_zero]
      rcases mul_eq_zero.mp hev0 with h1 | h2
      · exact (hlc_ne h1).elim
      · rcases mul_eq_zero.mp h2 with h3 | h4
        · exact (hprod_ne h3).elim
        · exact h4
    -- Take complex conjugate: ∑ (z - r) / normSq(z - r) = 0!
    -- Index by Fin L.length for clean Finset convex combination
    let n : ℕ := L.length
    have hn_pos : 0 < n := List.length_pos_of_ne_nil hL_ne
    let r : Fin n → ℂ := fun i => L[i.val]'(i.isLt)
    let w : Fin n → ℝ := fun i => (Complex.normSq (z - r i))⁻¹
    have hw_pos : ∀ i : Fin n, 0 < w i := by
      intro i
      have hne : z - r i ≠ 0 := sub_ne_zero.mpr (hzne (r i) (List.getElem_mem i.isLt))
      exact inv_pos.mpr (Complex.normSq_pos.mpr hne)
    let W : ℝ := ∑ i : Fin n, w i
    have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hfin_sum : ∑ i : Fin n, (z - r i)⁻¹ = 0 := by
      have hlist : (L.map (fun a => (z - a)⁻¹)).sum = ∑ i : Fin n, (z - r i)⁻¹ := by
        have h1 : L.map (fun a => (z - a)⁻¹) = List.ofFn (fun i : Fin n => (z - r i)⁻¹) := by
          refine List.ext_getElem (by simp [n]) fun i hi _ => ?_
          simp [r]
        rw [h1, List.sum_ofFn]
      rw [← hlist, hsum_inv]
    have hconj_sum : ∑ i : Fin n, ((w i : ℝ) : ℂ) * (z - r i) = 0 := by
      have h1 := congrArg (starRingEnd ℂ) hfin_sum
      rw [map_sum, map_zero] at h1
      have hterm : ∀ i : Fin n, (starRingEnd ℂ) ((z - r i)⁻¹) = ((w i : ℝ) : ℂ) * (z - r i) := by
        intro i
        rw [Complex.inv_def, map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm]
      simpa only [hterm] using h1
    have hz_eq : z = ∑ i : Fin n, (w i / W) • r i := by
      have hsplit : ((W : ℝ) : ℂ) * z = ∑ i : Fin n, ((w i : ℝ) : ℂ) * r i := by
        have h1 : (∑ i : Fin n, ((w i : ℝ) : ℂ) * z) - (∑ i : Fin n, ((w i : ℝ) : ℂ) * r i) = 0 := by
          rw [← Finset.sum_sub_distrib]
          simpa only [mul_sub] using hconj_sum
        have h2 : ∑ i : Fin n, ((w i : ℝ) : ℂ) * z = ((W : ℝ) : ℂ) * z := by
          rw [← Finset.sum_mul]
          dsimp only [W]
          rw [Complex.ofReal_sum]
        rw [h2] at h1
        exact sub_eq_zero.mp h1
      have hW_ne : ((W : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hW_pos)
      calc
        z = ((W : ℝ) : ℂ)⁻¹ * (((W : ℝ) : ℂ) * z) := by field_simp [hW_ne]
        _ = ((W : ℝ) : ℂ)⁻¹ * (∑ i : Fin n, ((w i : ℝ) : ℂ) * r i) := by rw [hsplit]
        _ = ∑ i : Fin n, (w i / W) • r i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Complex.real_smul, Complex.ofReal_div]
              ring
    rw [hz_eq]
    refine (convex_convexHull ℝ {a : ℂ | P.IsRoot a}).sum_mem
      (fun i _ => div_nonneg (le_of_lt (hw_pos i)) (le_of_lt hW_pos)) ?_ ?_
    · rw [← Finset.sum_div, div_self (ne_of_gt hW_pos)]
    · intro i _
      exact subset_convexHull ℝ _ (hL_roots (r i) (List.getElem_mem i.isLt))

/-- **Darboux's Intermediate Value Theorem for Derivatives (1875)**:
    If `f : ℝ → ℝ` has derivative `f'` at every point of `[a, b]` (`a ≤ b`), then `f'` attains
    every value between `f' a` and `f' b` on `[a, b]` (both increasing and decreasing orientations). -/
theorem darboux_derivative_ivt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x) :
    Set.Icc (f' a) (f' b) ⊆ f' '' Set.Icc a b ∧
    Set.Icc (f' b) (f' a) ⊆ f' '' Set.Icc a b :=
  ⟨fun _ hm => exists_hasDerivWithinAt_eq_of_ge_of_le hab hderiv hm.1 hm.2,
   fun _ hm => exists_hasDerivWithinAt_eq_of_le_of_ge hab hderiv hm.2 hm.1⟩

end GaussLucasDarboux
