import Mathlib

/-!
# Chevalley-Warning Theorem (1935) & Alon's Combinatorial Nullstellensatz (1999)
# in Standalone Lean 4 + Mathlib

Machine-checked formalization of two foundational multivariate polynomial theorems over fields:

1. **Finite-Field Power-Sum & Low-Degree Polynomial Vanishing**:
   - `finfield_pow_sum_eq_zero`: over ANY finite field `F` of cardinality `q`, for every
     `k < q - 1`, `∑ x : F, x ^ k = 0`.
   - `finfield_mvpoly_sum_eq_zero`: for ANY `P : MvPolynomial (Fin n) F` with
     `P.totalDegree < n * (q - 1)`, `∑ a : Fin n → F, P.eval a = 0`.

2. **Chevalley-Warning Theorem (Chevalley 1935, Warning 1935)**:
   - `chevalley_warning`: for ANY finite field `F` of prime characteristic `p` (`CharP F p`)
     and ANY finite system `f : ι → MvPolynomial (Fin n) F` with `∑ j, (f j).totalDegree < n`,
     **`p ∣ #{a : Fin n → F | ∀ j, (f j).eval a = 0}`**!
   - `chevalley_warning_nontrivial_root`: if `∑ j, (f j).totalDegree < n` and `a0` is a common
     root, then there exists a **distinct** common root `a1 ≠ a0`!

3. **Alon's Combinatorial Nullstellensatz (Alon, Comb. Probab. Comput. 1999, Theorem 1.2)**:
   - `alon_combinatorial_nullstellensatz`: over ANY field `F` (finite or infinite, arbitrary
     characteristic), for ANY `f : MvPolynomial (Fin n) F`, exponent tuple `t : Fin n → ℕ`
     with `f.totalDegree ≤ ∑ i, t i` and `coeff t f ≠ 0`, and ANY finite grids `S : Fin n → Finset F`
     with `∀ i, t i < (S i).card`, there exists `a : Fin n → F` with `∀ i, a i ∈ S i` and
     **`f.eval a ≠ 0`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace ChevalleyNullstellensatz

/-! ### Section 1: Finite-Field Power-Sum & Low-Degree Polynomial Vanishing -/

/-- **Finite-Field Power-Sum Vanishing**:
    over ANY finite field `F`, for every `k < Fintype.card F - 1`, `∑ x : F, x ^ k = 0`. -/
theorem finfield_pow_sum_eq_zero {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (hk : k < Fintype.card F - 1) :
    (∑ x : F, x ^ k) = 0 := by
  classical
  have hcard_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    obtain ⟨p, hp⟩ := CharP.exists F
    have := hp
    obtain ⟨m, _, hcard⟩ := FiniteField.card F p
    rw [hcard, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (ne_of_gt m.pos)]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hgk_ne1 : (g : F) ^ k ≠ 1 := by
      intro heq
      have hgku : g ^ k = 1 := by
        ext
        simpa using heq
      have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hgku
      have hle : orderOf g ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
      omega
    have hsum_eq : (g : F) ^ k * (∑ x : F, x ^ k) = ∑ x : F, x ^ k := by
      rw [Finset.mul_sum]
      calc (∑ x : F, (g : F) ^ k * x ^ k)
          = ∑ x : F, ((g : F) * x) ^ k := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_pow]
        _ = ∑ x : F, x ^ k := Equiv.sum_comp (Equiv.mulLeft₀ (g : F) g.ne_zero) (fun x : F => x ^ k)
    have hfactor : ((g : F) ^ k - 1) * (∑ x : F, x ^ k) = 0 := by
      linear_combination hsum_eq
    have hsub_ne : (g : F) ^ k - 1 ≠ 0 := sub_ne_zero.mpr hgk_ne1
    exact (mul_eq_zero.mp hfactor).resolve_left hsub_ne

/-- **Low-Degree Multivariate Polynomial Sum Vanishing over `F^n`**:
    if `P : MvPolynomial (Fin n) F` has `P.totalDegree < n * (Fintype.card F - 1)`, then
    `∑ a : Fin n → F, P.eval a = 0`. -/
theorem finfield_mvpoly_sum_eq_zero {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree < n * (Fintype.card F - 1)) :
    (∑ a : Fin n → F, MvPolynomial.eval a P) = 0 := by
  classical
  have heval : ∀ a : Fin n → F,
      MvPolynomial.eval a P = ∑ d ∈ P.support, P.coeff d * ∏ i : Fin n, (a i) ^ (d i) := by
    intro a
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype d (fun i e => (a i) ^ e) (fun _ => pow_zero _)]
  simp_rw [heval]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [← Finset.mul_sum]
  suffices hmon : (∑ a : Fin n → F, ∏ i : Fin n, (a i) ^ (d i)) = 0 by
    rw [hmon, mul_zero]
  have hprod_sum : (∑ a : Fin n → F, ∏ i : Fin n, (a i) ^ (d i)) =
      ∏ i : Fin n, ∑ x : F, x ^ (d i) := by
    simpa using (Fintype.prod_sum (fun (i : Fin n) (x : F) => x ^ (d i))).symm
  rw [hprod_sum]
  have hd_sum_lt : (∑ i : Fin n, d i) < ∑ _i : Fin n, (Fintype.card F - 1) := by
    have hle : d.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
    have hsum_eq : d.sum (fun _ e => e) = ∑ i : Fin n, d i :=
      Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨i0, _, hi0⟩ := Finset.exists_lt_of_sum_lt hd_sum_lt
  exact Finset.prod_eq_zero (Finset.mem_univ i0) (finfield_pow_sum_eq_zero (d i0) hi0)

/-! ### Section 2: Chevalley-Warning Theorem (1935) -/

/-- **Chevalley-Warning Theorem (1935)**:
    over ANY finite field `F` with `CharP F p` (`p` prime) and ANY finite family of polynomials
    `f : ι → MvPolynomial (Fin n) F` satisfying `∑ j, (f j).totalDegree < n`,
    the number of common zeros in `F^n` is divisible by `p`:
    **`p ∣ #{a : Fin n → F | ∀ j, (f j).eval a = 0}`**! -/
theorem chevalley_warning {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] {n p : ℕ} [CharP F p]
    (f : ι → MvPolynomial (Fin n) F)
    (hdeg : (∑ j : ι, (f j).totalDegree) < n) :
    p ∣ (Finset.univ.filter (fun a : Fin n → F => ∀ j : ι, MvPolynomial.eval a (f j) = 0)).card := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqm1_pos : 0 < q - 1 := by omega
  let P : MvPolynomial (Fin n) F := ∏ j : ι, (1 - (f j) ^ (q - 1))
  have hP_deg : P.totalDegree < n * (q - 1) := by
    have hprod_deg : ∀ (s : Finset ι) (g : ι → MvPolynomial (Fin n) F),
        (∏ j ∈ s, g j).totalDegree ≤ ∑ j ∈ s, (g j).totalDegree := by
      intro s g
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
    have h1 : P.totalDegree ≤ ∑ j : ι, (1 - (f j) ^ (q - 1)).totalDegree :=
      hprod_deg Finset.univ (fun j => 1 - (f j) ^ (q - 1))
    have h2 : ∀ j : ι, (1 - (f j) ^ (q - 1)).totalDegree ≤ (q - 1) * (f j).totalDegree := by
      intro j
      calc (1 - (f j) ^ (q - 1)).totalDegree
          ≤ max (1 : MvPolynomial (Fin n) F).totalDegree ((f j) ^ (q - 1)).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
        _ = ((f j) ^ (q - 1)).totalDegree := by
              rw [MvPolynomial.totalDegree_one, Nat.zero_max]
        _ ≤ (q - 1) * (f j).totalDegree := MvPolynomial.totalDegree_pow (f j) (q - 1)
    have h3 : P.totalDegree ≤ (q - 1) * ∑ j : ι, (f j).totalDegree := by
      calc P.totalDegree
          ≤ ∑ j : ι, (1 - (f j) ^ (q - 1)).totalDegree := h1
        _ ≤ ∑ j : ι, (q - 1) * (f j).totalDegree := Finset.sum_le_sum fun j _ => h2 j
        _ = (q - 1) * ∑ j : ι, (f j).totalDegree := (Finset.mul_sum _ _ _).symm
    have h4 : (q - 1) * ∑ j : ι, (f j).totalDegree < n * (q - 1) := by
      rw [mul_comm n (q - 1)]
      exact Nat.mul_lt_mul_of_pos_left hdeg hqm1_pos
    exact lt_of_le_of_lt h3 h4
  have hP_sum : (∑ a : Fin n → F, MvPolynomial.eval a P) = 0 :=
    finfield_mvpoly_sum_eq_zero P hP_deg
  have hP_ind : ∀ a : Fin n → F,
      MvPolynomial.eval a P = if (∀ j : ι, MvPolynomial.eval a (f j) = 0) then (1 : F) else 0 := by
    intro a
    have hprod : MvPolynomial.eval a P = ∏ j : ι, (1 - (MvPolynomial.eval a (f j)) ^ (q - 1)) := by
      simp [P, map_prod, map_sub, map_one, map_pow]
    rw [hprod]
    split_ifs with hroot
    · refine Finset.prod_eq_one fun j _ => ?_
      rw [hroot j, zero_pow (ne_of_gt hqm1_pos), sub_zero]
    · push Not at hroot
      obtain ⟨j0, hj0⟩ := hroot
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      rw [FiniteField.pow_card_sub_one_eq_one _ hj0, sub_self]
  have hcard_cast :
      (((Finset.univ.filter (fun a : Fin n → F => ∀ j : ι, MvPolynomial.eval a (f j) = 0)).card : ℕ) : F) = 0 := by
    rw [← Finset.sum_boole]
    calc (∑ a : Fin n → F, if ∀ j : ι, MvPolynomial.eval a (f j) = 0 then (1 : F) else 0)
        = ∑ a : Fin n → F, MvPolynomial.eval a P := Finset.sum_congr rfl fun a _ => (hP_ind a).symm
      _ = 0 := hP_sum
  exact (CharP.cast_eq_zero_iff F p _).mp hcard_cast

/-- **Chevalley-Warning Non-Trivial Common Root Corollary**:
    if `∑ j, (f j).totalDegree < n` over a finite field `F` of prime characteristic `p` and
    `a0` is a common root, then there exists a SECOND common root `a1 ≠ a0`! -/
theorem chevalley_warning_nontrivial_root {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] {n p : ℕ} [CharP F p]
    (f : ι → MvPolynomial (Fin n) F)
    (hdeg : (∑ j : ι, (f j).totalDegree) < n)
    (a0 : Fin n → F) (ha0 : ∀ j : ι, MvPolynomial.eval a0 (f j) = 0) :
    ∃ a1 : Fin n → F, a1 ≠ a0 ∧ ∀ j : ι, MvPolynomial.eval a1 (f j) = 0 := by
  classical
  let V := Finset.univ.filter (fun a : Fin n → F => ∀ j : ι, MvPolynomial.eval a (f j) = 0)
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have hdvd : p ∣ V.card := chevalley_warning f hdeg
  have ha0_mem : a0 ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ a0, ha0⟩
  have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨a0, ha0_mem⟩
  have hVge : 2 ≤ V.card := le_trans hp_prime.two_le (Nat.le_of_dvd hVpos hdvd)
  have hne : (V.erase a0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha0_mem]
    omega
  obtain ⟨a1, ha1⟩ := hne
  exact ⟨a1, Finset.ne_of_mem_erase ha1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1)).2⟩

/-! ### Section 3: Alon's Combinatorial Nullstellensatz (1999, Theorem 1.2) -/

/-- Degree-preserving univariate reduction of `g : Polynomial (MvPolynomial (Fin n) F)` modulo
    a monic vanishing polynomial `q0 = ∏ s ∈ S0, (X - C s)` of degree `d0 + 1`. -/
private lemma reduce_poly_deg {F : Type*} [Field F] {n : ℕ}
    (d0 D : ℕ) (S0 : Finset F) (hS0 : S0.card = d0 + 1) (t' : Fin n →₀ ℕ)
    (ht'_sum : t'.sum (fun _ e => e) + d0 = D) :
    ∀ (N : ℕ) (g : Polynomial (MvPolynomial (Fin n) F)),
      g.natDegree ≤ N →
      (∀ k : ℕ, ∀ m ∈ (g.coeff k).support, m.sum (fun _ e => e) + k ≤ D) →
      ∃ r : Polynomial (MvPolynomial (Fin n) F),
        r.natDegree ≤ d0 ∧
        (∀ k : ℕ, ∀ m ∈ (r.coeff k).support, m.sum (fun _ e => e) + k ≤ D) ∧
        (r.coeff d0).coeff t' = (g.coeff d0).coeff t' ∧
        (∀ x0 ∈ S0, ∀ a' : Fin n → F,
          (r.map (MvPolynomial.eval a')).eval x0 = (g.map (MvPolynomial.eval a')).eval x0) := by
  classical
  let q0 : Polynomial F := ∏ s ∈ S0, (Polynomial.X - Polynomial.C s)
  have hq0_monic : q0.Monic :=
    Polynomial.monic_prod_of_monic S0 _ fun s _ => Polynomial.monic_X_sub_C s
  have hq0_deg : q0.natDegree = d0 + 1 := by
    rw [Polynomial.natDegree_prod_of_monic S0 _ (fun s _ => Polynomial.monic_X_sub_C s)]
    simp [hS0]
  have hq0_eval : ∀ x0 ∈ S0, q0.eval x0 = 0 := by
    intro x0 hx0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hx0 (by simp)
  let q0L : Polynomial (MvPolynomial (Fin n) F) := q0.map MvPolynomial.C
  have hq0L_monic : q0L.Monic := hq0_monic.map MvPolynomial.C
  have hq0L_deg : q0L.natDegree = d0 + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin n) F), hq0_deg]
  intro N
  induction N with
  | zero =>
      intro g hgN hbd
      exact ⟨g, by omega, hbd, rfl, fun _ _ _ => rfl⟩
  | succ N ih =>
      intro g hgN hbd
      by_cases hle : g.natDegree ≤ d0
      · exact ⟨g, hle, hbd, rfl, fun _ _ _ => rfl⟩
      · have hk_ge : d0 + 1 ≤ g.natDegree := by omega
        set k := g.natDegree
        set c := g.coeff k
        let shift := k - (d0 + 1)
        let subPoly : Polynomial (MvPolynomial (Fin n) F) :=
          Polynomial.C c * Polynomial.X ^ shift * q0L
        let g' := g - subPoly
        have hsub_coeff : ∀ j : ℕ,
            subPoly.coeff j =
              if shift ≤ j then c * MvPolynomial.C (q0.coeff (j - shift)) else 0 := by
          intro j
          dsimp only [subPoly, q0L]
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          split_ifs with hj
          · rw [Polynomial.coeff_map]
          · rw [mul_zero]
        have hsub_deg_eq : subPoly.coeff k = c := by
          rw [hsub_coeff k]
          have hle_k : shift ≤ k := by omega
          have hdiff : k - shift = d0 + 1 := by omega
          simp only [hle_k, ↓reduceIte, hdiff]
          rw [← hq0_deg, Polynomial.coeff_natDegree, hq0_monic.leadingCoeff, map_one, mul_one]
        have hsub_high : ∀ j : ℕ, k < j → subPoly.coeff j = 0 := by
          intro j hj
          rw [hsub_coeff j]
          split_ifs with hsh
          · have hgt : q0.natDegree < j - shift := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, mul_zero]
          · rfl
        have hg'_deg : g'.natDegree ≤ N := by
          have hk_le : k ≤ N + 1 := hgN
          by_cases hg'0 : g' = 0
          · simp [hg'0]
          · have hlt : g'.natDegree < k := by
              rw [Polynomial.natDegree_lt_iff_degree_lt hg'0]
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro j hj
              rw [Polynomial.coeff_sub]
              by_cases hjk : j = k
              · subst hjk
                rw [hsub_deg_eq, sub_self]
              · have hgt : k < j := lt_of_le_of_ne hj (Ne.symm hjk)
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, hsub_high j hgt, sub_zero]
            omega
        have hg'_bd : ∀ j : ℕ, ∀ m ∈ (g'.coeff j).support, m.sum (fun _ e => e) + j ≤ D := by
          intro j m hm
          rw [Polynomial.coeff_sub] at hm
          by_cases hgt : k < j
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, hsub_high j hgt, sub_zero] at hm
            simp at hm
          · have hj_le_k : j ≤ k := Nat.le_of_not_lt hgt
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hm
            by_cases hmg : (g.coeff j).coeff m ≠ 0
            · exact hbd j m (MvPolynomial.mem_support_iff.mpr hmg)
            · push Not at hmg
              have hms : (subPoly.coeff j).coeff m ≠ 0 := by
                intro hs0; exact hm (by rw [hmg, hs0, sub_self])
              rw [hsub_coeff j] at hms
              split_ifs at hms with hsh
              · have hcm : m ∈ c.support := by
                  rw [MvPolynomial.mem_support_iff]
                  intro hc0
                  rw [mul_comm c, MvPolynomial.coeff_C_mul, hc0, mul_zero] at hms
                  exact hms rfl
                have hck := hbd k m hcm
                omega
              · simp at hms
        have hg'_coeff_t' : (g'.coeff d0).coeff t' = (g.coeff d0).coeff t' := by
          rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub]
          have hzero : (subPoly.coeff d0).coeff t' = 0 := by
            rw [hsub_coeff d0]
            split_ifs with hsh
            · rw [mul_comm c, MvPolynomial.coeff_C_mul]
              have hct' : c.coeff t' = 0 := by
                by_contra hne
                have hmem : t' ∈ c.support := MvPolynomial.mem_support_iff.mpr hne
                have hck := hbd k t' hmem
                omega
              rw [hct', mul_zero]
            · simp
          rw [hzero, sub_zero]
        have hg'_eval : ∀ x0 ∈ S0, ∀ a' : Fin n → F,
            (g'.map (MvPolynomial.eval a')).eval x0 = (g.map (MvPolynomial.eval a')).eval x0 := by
          intro x0 hx0 a'
          have hmap_sub :
              (subPoly.map (MvPolynomial.eval a')).eval x0 = 0 := by
            dsimp only [subPoly, q0L]
            simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
                       Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            have hq_map : (q0.map MvPolynomial.C).map (MvPolynomial.eval a') = q0 := by
              rw [Polynomial.map_map]
              have hcomp : (MvPolynomial.eval a').comp MvPolynomial.C = RingHom.id F := by
                ext x; simp
              rw [hcomp, Polynomial.map_id]
            rw [hq_map, hq0_eval x0 hx0, mul_zero]
          simp only [g', Polynomial.map_sub, Polynomial.eval_sub, hmap_sub, sub_zero]
        obtain ⟨r, hr_deg, hr_bd, hr_coeff, hr_eval⟩ := ih g' hg'_deg hg'_bd
        exact ⟨r, hr_deg, hr_bd, hr_coeff.trans hg'_coeff_t',
               fun x0 hx0 a' => (hr_eval x0 hx0 a').trans (hg'_eval x0 hx0 a')⟩

/-- **Alon's Combinatorial Nullstellensatz (Comb. Probab. Comput. 1999, Theorem 1.2)**:
    over ANY field `F`, for ANY `f : MvPolynomial (Fin n) F`, degree tuple `t : Fin n → ℕ`,
    and finite subsets `S : Fin n → Finset F` such that:
    1. `f.totalDegree ≤ ∑ i, t i`,
    2. `f.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0`, and
    3. `∀ i, t i < (S i).card`,
    there exists `a : Fin n → F` with `∀ i, a i ∈ S i` and **`f.eval a ≠ 0`**! -/
theorem alon_combinatorial_nullstellensatz {F : Type*} [Field F] :
    ∀ {n : ℕ} (f : MvPolynomial (Fin n) F) (t : Fin n → ℕ) (S : Fin n → Finset F),
      f.totalDegree ≤ ∑ i : Fin n, t i →
      f.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0 →
      (∀ i : Fin n, t i < (S i).card) →
      ∃ a : Fin n → F, (∀ i : Fin n, a i ∈ S i) ∧ MvPolynomial.eval a f ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
      intro f t S hdeg hcoeff _
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      have h0 : f = MvPolynomial.C (f.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by simpa using hdeg))
      have ht0 : Finsupp.equivFunOnFinite.symm t = 0 := by
        ext i; exact Fin.elim0 i
      rw [h0, MvPolynomial.eval_C, ← ht0]
      exact hcoeff
  | succ n ih =>
      intro f t S hdeg hcoeff hcard
      let d0 := t 0
      let t' : Fin n → ℕ := fun i => t i.succ
      let t'f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t'
      let D := ∑ i : Fin (n + 1), t i
      have hD_split : (∑ i : Fin n, t' i) + d0 = D := by
        dsimp only [D, d0, t']
        rw [Fin.sum_univ_succ, add_comm]
      have ht'f_sum : t'f.sum (fun _ e => e) + d0 = D := by
        have h1 : t'f.sum (fun _ e => e) = ∑ i : Fin n, t' i := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          rfl
        rw [h1, hD_split]
      obtain ⟨S0, hS0_sub, hS0_card⟩ :=
        Finset.exists_subset_card_eq (Nat.succ_le_of_lt (hcard 0))
      let g : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n f
      have hg_bd : ∀ k : ℕ, ∀ m ∈ (g.coeff k).support, m.sum (fun _ e => e) + k ≤ D := by
        intro k m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff] at hm
        have hmem_f : m.cons k ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
        have hle := MvPolynomial.le_totalDegree hmem_f
        have hcons_sum : (m.cons k).sum (fun _ e => e) = m.sum (fun _ e => e) + k := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ,
              Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp [Finsupp.cons_zero, Finsupp.cons_succ, add_comm]
        omega
      have hg_coeff_ne : (g.coeff d0).coeff t'f ≠ 0 := by
        rw [MvPolynomial.finSuccEquiv_coeff_coeff]
        have hcons : t'f.cons d0 = Finsupp.equivFunOnFinite.symm t := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [d0, Finsupp.cons_zero]
          · intro j; simp [t'f, t', Finsupp.cons_succ]
        rw [hcons]
        exact hcoeff
      obtain ⟨r, hr_deg, hr_bd, hr_coeff_eq, hr_eval⟩ :=
        reduce_poly_deg d0 D S0 hS0_card t'f ht'f_sum g.natDegree g le_rfl hg_bd
      let c_top : MvPolynomial (Fin n) F := r.coeff d0
      have hc_top_deg : c_top.totalDegree ≤ ∑ i : Fin n, t' i := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hbm := hr_bd d0 m hm
        omega
      have hc_top_ne : c_top.coeff t'f ≠ 0 := by
        dsimp only [c_top]
        rw [hr_coeff_eq]
        exact hg_coeff_ne
      obtain ⟨a', ha'_mem, ha'_ne⟩ := ih c_top t' (fun i => S i.succ) hc_top_deg hc_top_ne (fun i => hcard i.succ)
      let u : Polynomial F := r.map (MvPolynomial.eval a')
      have hu_coeff : u.coeff d0 ≠ 0 := by
        dsimp only [u]
        rw [Polynomial.coeff_map]
        exact ha'_ne
      have hu_ne : u ≠ 0 := fun hu0 => hu_coeff (by simp [hu0])
      have hu_deg : u.natDegree ≤ d0 := le_trans Polynomial.natDegree_map_le hr_deg
      have hex_x0 : ∃ x0 ∈ S0, u.eval x0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsub : S0.val ⊆ u.roots := by
          intro x hx
          rw [Polynomial.mem_roots hu_ne]
          exact hall x hx
        have hle_m : S0.val ≤ u.roots := (Multiset.le_iff_subset S0.nodup).mpr hsub
        have hle_card : S0.card ≤ u.roots.card := Multiset.card_le_card hle_m
        have hroots_le : u.roots.card ≤ u.natDegree := Polynomial.card_roots' u
        omega
      obtain ⟨x0, hx0_S0, hu_x0_ne⟩ := hex_x0
      refine ⟨Fin.cons x0 a', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hS0_sub hx0_S0
        · intro j; exact ha'_mem j
      · have heval_eq : MvPolynomial.eval (Fin.cons x0 a') f = (g.map (MvPolynomial.eval a')).eval x0 := by
          simpa [g] using (MvPolynomial.eval_eq_eval_mv_eval' a' x0 f)
        rw [heval_eq, ← hr_eval x0 hx0_S0 a']
        exact hu_x0_ne

end ChevalleyNullstellensatz
