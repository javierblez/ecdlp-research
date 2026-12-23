import Mathlib

open Polynomial Matrix WeierstrassCurve
open scoped BigOperators

/-!
# Semaev S4/S5 Common-Root Chain Criteria and Affine Short-Weierstrass Signed-Sum Bridge

This standalone Lean 4 + Mathlib formalization establishes:
1. An ascending-degree Sylvester resultant `sylvRes f g m n` and the general common-root
   equivalence `sylvRes_eq_zero_iff_exists_common_root` over any algebraically closed field `K`
   under exact-degree hypotheses `f.natDegree = m`, `g.natDegree = n` (`m, n > 0`).
2. Exact degree-preservation theorems for `S3Poly` (`x ≠ y → natDegree = 2`) and
   `S4Poly` (`S3eval a b x1 x2 x3 ≠ 0 → natDegree = 4`, via the leading-coefficient identity
   `(S4Poly a b x1 x2 x3).coeff 4 = (S3eval a b x1 x2 x3) ^ 2`), yielding the common-root
   chain equivalences `S4_eq_zero_iff_common_root`, `S5_eq_zero_iff_common_root`, and
   `S5_eq_zero_iff_common_root_chain`.
3. The affine short-Weierstrass point-sum / signed-sum bridge to Semaev `S3` over arbitrary
   fields (`S3eval_factor_addX`, `S3eval_factor_doubleX`, `S3eval_eq_zero_iff_signed_sum_points`,
   `S3eval_eq_zero_iff_signed_double_points`) and its lifting over algebraically closed fields
   for `S3`, `S4`, and `S5`.

All results are purely algebraic/geometric equivalences; no algorithmic or sub-sqrt ECDLP
claim is made.
-/

namespace SemaevBridge

/-! ## Section 1: Sylvester resultant and common-root criterion -/

section Sylvester

/-- Ascending-degree `(n + m) × (n + m)` Sylvester matrix for polynomials `f` (deg ≤ m)
and `g` (deg ≤ n). The first `n` columns contain shifted coefficients of `f`, and the
last `m` columns contain shifted coefficients of `g`. -/
noncomputable def sylvMat {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  fun r c =>
    Fin.addCases
      (m := n) (n := m)
      (fun j => if (j : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) - (j : ℕ) ≤ m
        then f.coeff ((r : ℕ) - (j : ℕ)) else 0)
      (fun k => if (k : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) - (k : ℕ) ≤ n
        then g.coeff ((r : ℕ) - (k : ℕ)) else 0)
      c

/-- Resultant defined as the determinant of the ascending-degree Sylvester matrix. -/
noncomputable def sylvRes {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) : R :=
  (sylvMat f g m n).det

private lemma band_sum_eval {R : Type*} [CommRing R] (f : R[X]) (m n : ℕ)
    (hm : f.natDegree ≤ m) (j : ℕ) (hj : j < n) (t : R) :
    (∑ r : Fin (n + m),
      (if j ≤ (r : ℕ) ∧ (r : ℕ) - j ≤ m then f.coeff ((r : ℕ) - j) else 0) * t ^ (r : ℕ)) =
      t ^ j * f.eval t := by
  have hite : ∀ r : Fin (n + m),
      (if j ≤ (r : ℕ) ∧ (r : ℕ) - j ≤ m then f.coeff ((r : ℕ) - j) else 0) * t ^ (r : ℕ) =
        if j ≤ (r : ℕ) ∧ (r : ℕ) - j ≤ m then f.coeff ((r : ℕ) - j) * t ^ (r : ℕ) else 0 := by
    intro r; split_ifs <;> simp
  simp_rw [hite]
  rw [← Finset.sum_filter]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.mul_sum]
  refine Finset.sum_bij'
    (fun (r : Fin (n + m)) _ => (r : ℕ) - j)
    (fun d hd => ⟨j + d, by
      have hd' : d < m + 1 := Finset.mem_range.mp hd
      omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    have hband := (Finset.mem_filter.mp hr).2
    exact Finset.mem_range.mpr (by omega)
  · intro d hd
    have hd' : d < m + 1 := Finset.mem_range.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp; omega
  · intro r hr
    have hband := (Finset.mem_filter.mp hr).2
    ext; dsimp; omega
  · intro d hd
    dsimp; omega
  · intro r hr
    have hband := (Finset.mem_filter.mp hr).2
    have hpow : t ^ (r : ℕ) = t ^ j * t ^ ((r : ℕ) - j) := by
      rw [← pow_add, Nat.add_sub_of_le hband.1]
    rw [hpow]
    ring

private lemma sylvMat_transpose_mulVec_vandermonde {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n) (t : R) :
    let v : Fin (n + m) → R := fun r => t ^ (r : ℕ)
    ∀ c : Fin (n + m),
      ((sylvMat f g m n)ᵀ.mulVec v) c =
        Fin.addCases (m := n) (n := m)
          (fun j => t ^ (j : ℕ) * f.eval t)
          (fun k => t ^ (k : ℕ) * g.eval t)
          c := by
  intro v c
  rw [Matrix.mulVec, dotProduct]
  cases c using Fin.addCases with
  | left j =>
      simp only [Matrix.transpose_apply, sylvMat, Fin.addCases_left]
      exact band_sum_eval f m n hm (j : ℕ) j.isLt t
  | right k =>
      simp only [Matrix.transpose_apply, sylvMat, Fin.addCases_right]
      have hcomm := band_sum_eval g n m hn (k : ℕ) k.isLt t
      have hsum : (∑ r : Fin (n + m),
          (if (k : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) - (k : ℕ) ≤ n
            then g.coeff ((r : ℕ) - (k : ℕ)) else 0) * t ^ (r : ℕ)) =
          ∑ r : Fin (m + n),
          (if (k : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) - (k : ℕ) ≤ n
            then g.coeff ((r : ℕ) - (k : ℕ)) else 0) * t ^ (r : ℕ) := by
        exact Fintype.sum_equiv (finCongr (Nat.add_comm n m)) _ _ (fun _ => rfl)
      rw [hsum]
      exact hcomm

theorem sylvRes_eq_zero_of_common_root {K : Type*} [Field K]
    (f g : K[X]) (m n : ℕ) (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (hnm : 0 < n + m) {t : K} (hf : f.eval t = 0) (hg : g.eval t = 0) :
    sylvRes f g m n = 0 := by
  let v : Fin (n + m) → K := fun r => t ^ (r : ℕ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : v ⟨0, hnm⟩ = 0 := congrFun hv0 ⟨0, hnm⟩
    simp [v] at h0
  have hmul : (sylvMat f g m n)ᵀ.mulVec v = 0 := by
    ext c
    rw [sylvMat_transpose_mulVec_vandermonde f g m n hm hn t c]
    cases c using Fin.addCases with
    | left j => simp [hf]
    | right k => simp [hg]
  have hdetT : (sylvMat f g m n)ᵀ.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩
  rw [sylvRes, ← Matrix.det_transpose]
  exact hdetT

private noncomputable def vecLeft {R : Type*} [CommRing R] (m n : ℕ) (w : Fin (n + m) → R) : R[X] :=
  ∑ j : Fin n, C (w (Fin.castAdd m j)) * X ^ (j : ℕ)

private noncomputable def vecRight {R : Type*} [CommRing R] (m n : ℕ) (w : Fin (n + m) → R) : R[X] :=
  ∑ k : Fin m, C (w (Fin.natAdd n k)) * X ^ (k : ℕ)

private lemma poly_coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (F : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, F i).coeff d = ∑ i ∈ s, (F i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma coeff_vecLeft {R : Type*} [CommRing R] (m n : ℕ) (w : Fin (n + m) → R) (d : ℕ) :
    (vecLeft m n w).coeff d =
      if h : d < n then w (Fin.castAdd m ⟨d, h⟩) else 0 := by
  unfold vecLeft
  rw [poly_coeff_finset_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨d, h⟩ : Fin n)]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro j _ hne
      have hval : (j : ℕ) ≠ d := fun heq => hne (Fin.ext heq)
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hval]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro j _
    have hval : (j : ℕ) ≠ d := by omega
    simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hval]

private lemma coeff_vecRight {R : Type*} [CommRing R] (m n : ℕ) (w : Fin (n + m) → R) (d : ℕ) :
    (vecRight m n w).coeff d =
      if h : d < m then w (Fin.natAdd n ⟨d, h⟩) else 0 := by
  unfold vecRight
  rw [poly_coeff_finset_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨d, h⟩ : Fin m)]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro k _ hne
      have hval : (k : ℕ) ≠ d := fun heq => hne (Fin.ext heq)
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hval]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro k _
    have hval : (k : ℕ) ≠ d := by omega
    simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hval]

private lemma natDegree_vecLeft_lt {R : Type*} [CommRing R] (m n : ℕ) (hn : 0 < n)
    (w : Fin (n + m) → R) :
    (vecLeft m n w).natDegree < n := by
  have hle : (vecLeft m n w).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [coeff_vecLeft]
    have hnot : ¬ d < n := by omega
    simp [hnot]
  omega

private lemma natDegree_vecRight_lt {R : Type*} [CommRing R] (m n : ℕ) (hm : 0 < m)
    (w : Fin (n + m) → R) :
    (vecRight m n w).natDegree < m := by
  have hle : (vecRight m n w).natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [coeff_vecRight]
    have hnot : ¬ d < m := by omega
    simp [hnot]
  omega

private lemma coeff_C_mul_X_pow_mul {R : Type*} [CommRing R] (a : R) (j : ℕ) (f : R[X]) (r : ℕ) :
    (C a * X ^ j * f).coeff r = if j ≤ r then a * f.coeff (r - j) else 0 := by
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

private lemma sylvMat_mulVec_eq_coeff {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (w : Fin (n + m) → R) (r : Fin (n + m)) :
    ((sylvMat f g m n).mulVec w) r =
      (vecLeft m n w * f + vecRight m n w * g).coeff (r : ℕ) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  rw [Polynomial.coeff_add, vecLeft, vecRight, Finset.sum_mul, Finset.sum_mul,
    poly_coeff_finset_sum, poly_coeff_finset_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [sylvMat, Fin.addCases_left]
    rw [coeff_C_mul_X_pow_mul]
    by_cases h1 : (j : ℕ) ≤ (r : ℕ)
    · by_cases h2 : (r : ℕ) - (j : ℕ) ≤ m
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, mul_comm]
      · rw [if_neg (fun h => h2 h.2), if_pos h1, zero_mul]
        have hlt : f.natDegree < (r : ℕ) - (j : ℕ) := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [sylvMat, Fin.addCases_right]
    rw [coeff_C_mul_X_pow_mul]
    by_cases h1 : (k : ℕ) ≤ (r : ℕ)
    · by_cases h2 : (r : ℕ) - (k : ℕ) ≤ n
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, mul_comm]
      · rw [if_neg (fun h => h2 h.2), if_pos h1, zero_mul]
        have hlt : g.natDegree < (r : ℕ) - (k : ℕ) := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

private lemma sylvMat_mulVec_zero_imp_poly_zero {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (hm_pos : 0 < m) (hn_pos : 0 < n) (w : Fin (n + m) → R)
    (hw : (sylvMat f g m n).mulVec w = 0) :
    vecLeft m n w * f + vecRight m n w * g = 0 := by
  ext d
  rw [Polynomial.coeff_zero]
  by_cases hd : d < n + m
  · have h := congrFun hw ⟨d, hd⟩
    rw [sylvMat_mulVec_eq_coeff f g m n hm hn w ⟨d, hd⟩] at h
    exact h
  · have hdeg1 : (vecLeft m n w * f).natDegree < n + m := by
      calc (vecLeft m n w * f).natDegree
          ≤ (vecLeft m n w).natDegree + f.natDegree := Polynomial.natDegree_mul_le
        _ < n + m := by have := natDegree_vecLeft_lt m n hn_pos w; omega
    have hdeg2 : (vecRight m n w * g).natDegree < n + m := by
      calc (vecRight m n w * g).natDegree
          ≤ (vecRight m n w).natDegree + g.natDegree := Polynomial.natDegree_mul_le
        _ < n + m := by have := natDegree_vecRight_lt m n hm_pos w; omega
    have hdeg : (vecLeft m n w * f + vecRight m n w * g).natDegree < n + m := by
      calc (vecLeft m n w * f + vecRight m n w * g).natDegree
          ≤ max (vecLeft m n w * f).natDegree (vecRight m n w * g).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ < n + m := max_lt hdeg1 hdeg2
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- General common-root criterion for the Sylvester resultant over an algebraically closed
field `K` under exact-degree hypotheses `f.natDegree = m`, `g.natDegree = n` (`m, n > 0`). -/
theorem sylvRes_eq_zero_iff_exists_common_root {K : Type*} [Field K] [IsAlgClosed K]
    (f g : K[X]) (m n : ℕ) (hm : f.natDegree = m) (hn : g.natDegree = n)
    (hm_pos : 0 < m) (hn_pos : 0 < n) :
    sylvRes f g m n = 0 ↔ ∃ t : K, f.eval t = 0 ∧ g.eval t = 0 := by
  classical
  constructor
  · intro hres
    obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hres
    have hpoly : vecLeft m n w * f + vecRight m n w * g = 0 :=
      sylvMat_mulVec_zero_imp_poly_zero f g m n hm.le hn.le hm_pos hn_pos w hw_zero
    have hf_ne : f ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hm; omega
    have hg_ne : g ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hn; omega
    have hu_ne : vecLeft m n w ≠ 0 := by
      intro hu0
      rw [hu0, zero_mul, zero_add] at hpoly
      have hv0 : vecRight m n w = 0 := (mul_eq_zero.mp hpoly).resolve_right hg_ne
      apply hw_ne
      ext c
      cases c using Fin.addCases with
      | left j =>
          have hcj := congrArg (fun p : K[X] => p.coeff (j : ℕ)) hu0
          rw [coeff_vecLeft, dif_pos j.isLt] at hcj
          simpa using hcj
      | right k =>
          have hck := congrArg (fun p : K[X] => p.coeff (k : ℕ)) hv0
          rw [coeff_vecRight, dif_pos k.isLt] at hck
          simpa using hck
    let d : K[X] := EuclideanDomain.gcd f g
    by_cases hd0 : d.natDegree = 0
    · exfalso
      have hd_ne : d ≠ 0 := by
        intro h0
        exact hf_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hd_eq : d = C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc_ne : d.coeff 0 ≠ 0 := by
        intro hc0
        apply hd_ne
        rw [hd_eq, hc0, map_zero]
      have hbez : d = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
        EuclideanDomain.gcd_eq_gcd_ab f g
      have huf : vecLeft m n w * f = -(vecRight m n w * g) := eq_neg_of_add_eq_zero_left hpoly
      have hdvd : g ∣ d * vecLeft m n w := by
        refine ⟨vecLeft m n w * EuclideanDomain.gcdB f g -
          vecRight m n w * EuclideanDomain.gcdA f g, ?_⟩
        calc d * vecLeft m n w
            = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) *
                vecLeft m n w := by rw [hbez]
          _ = (vecLeft m n w * f) * EuclideanDomain.gcdA f g +
                g * (vecLeft m n w * EuclideanDomain.gcdB f g) := by ring
          _ = (-(vecRight m n w * g)) * EuclideanDomain.gcdA f g +
                g * (vecLeft m n w * EuclideanDomain.gcdB f g) := by rw [huf]
          _ = g * (vecLeft m n w * EuclideanDomain.gcdB f g -
                vecRight m n w * EuclideanDomain.gcdA f g) := by ring
      have hdvd_u : g ∣ vecLeft m n w := by
        rcases hdvd with ⟨q, hq⟩
        refine ⟨C (d.coeff 0)⁻¹ * q, ?_⟩
        have hinv : C (d.coeff 0)⁻¹ * d = 1 := by
          calc C (d.coeff 0)⁻¹ * d
              = C (d.coeff 0)⁻¹ * C (d.coeff 0) := congrArg (C (d.coeff 0)⁻¹ * ·) hd_eq
            _ = C ((d.coeff 0)⁻¹ * d.coeff 0) := by rw [← map_mul]
            _ = C 1 := by rw [inv_mul_cancel₀ hc_ne]
            _ = 1 := map_one C
        have hmul : C (d.coeff 0)⁻¹ * (d * vecLeft m n w) =
            C (d.coeff 0)⁻¹ * (g * q) := congrArg (C (d.coeff 0)⁻¹ * ·) hq
        calc vecLeft m n w = 1 * vecLeft m n w := (one_mul _).symm
          _ = (C (d.coeff 0)⁻¹ * d) * vecLeft m n w := by rw [hinv]
          _ = C (d.coeff 0)⁻¹ * (d * vecLeft m n w) := by ring
          _ = C (d.coeff 0)⁻¹ * (g * q) := hmul
          _ = g * (C (d.coeff 0)⁻¹ * q) := by ring
      have hdeg_le : g.natDegree ≤ (vecLeft m n w).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_u hu_ne
      have hdeg_lt : (vecLeft m n w).natDegree < n := natDegree_vecLeft_lt m n hn_pos w
      omega
    · have hd_deg : d.degree ≠ 0 := by
        intro h
        exact hd0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h))
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root d hd_deg
      have ht_eval : d.eval t = 0 := Polynomial.IsRoot.def.mp ht
      obtain ⟨qf, hqf⟩ := EuclideanDomain.gcd_dvd_left f g
      obtain ⟨qg, hqg⟩ := EuclideanDomain.gcd_dvd_right f g
      refine ⟨t, ?_, ?_⟩
      · rw [hqf, Polynomial.eval_mul, ht_eval, zero_mul]
      · rw [hqg, Polynomial.eval_mul, ht_eval, zero_mul]
  · rintro ⟨t, hf, hg⟩
    exact sylvRes_eq_zero_of_common_root f g m n hm.le hn.le (by omega) hf hg

private lemma coeff_quad {R : Type*} [CommRing R] (c2 c1 c0 : R) (d : ℕ) :
    (C c2 * X ^ 2 + C c1 * X + C c0).coeff d =
      if d = 0 then c0 else if d = 1 then c1 else if d = 2 then c2 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  rcases d with _ | _ | _ | d <;> simp

/-- Explicit closed-form formula for the `(2, 2)` Sylvester resultant of two quadratics. -/
theorem sylvRes_two_two {R : Type*} [CommRing R] (a2 a1 a0 b2 b1 b0 : R) :
    sylvRes (C a2 * X ^ 2 + C a1 * X + C a0) (C b2 * X ^ 2 + C b1 * X + C b0) 2 2 =
      (a2 * b0 - a0 * b2) ^ 2 - (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1) := by
  unfold sylvRes
  let f : R[X] := C a2 * X ^ 2 + C a1 * X + C a0
  let g : R[X] := C b2 * X ^ 2 + C b1 * X + C b0
  have hM : sylvMat f g 2 2 = !![a0, 0, b0, 0; a1, a0, b1, b0; a2, a1, b2, b1; 0, a2, 0, b2] := by
    ext r c
    cases c using Fin.addCases with
    | left j =>
        simp only [sylvMat, Fin.addCases_left]
        fin_cases r <;> fin_cases j <;>
          simp [f, coeff_quad]
    | right k =>
        simp only [sylvMat, Fin.addCases_right]
        fin_cases r <;> fin_cases k <;>
          simp [g, coeff_quad]
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove, Fin.isValue]
  norm_num [Fin.lt_def]
  ring

end Sylvester

/-! ## Section 2: Semaev `S_3`, `S_4`, `S_5` definitions, degree preservation, and chain iffs -/

section SemaevChain

/-- Scalar Semaev summation polynomial `S_3(x, y, z)` for `y^2 = x^3 + a x + b`. -/
def S3eval {R : Type*} [CommRing R] (a b x y z : R) : R :=
  (x - y) ^ 2 * z ^ 2 - 2 * ((x + y) * (x * y + a) + 2 * b) * z +
    ((x * y - a) ^ 2 - 4 * b * (x + y))

theorem S3eval_symm_xy {R : Type*} [CommRing R] (a b x y z : R) :
    S3eval a b x y z = S3eval a b y x z := by
  unfold S3eval; ring

theorem S3eval_symm_yz {R : Type*} [CommRing R] (a b x y z : R) :
    S3eval a b x y z = S3eval a b x z y := by
  unfold S3eval; ring

theorem S3eval_symm_xz {R : Type*} [CommRing R] (a b x y z : R) :
    S3eval a b x y z = S3eval a b z y x := by
  unfold S3eval; ring

/-- Pair coefficients `A, B, C` of `S_3(x, y, Z)` viewed as a quadratic in `Z`. -/
def pairA {R : Type*} [CommRing R] (x y : R) : R := (x - y) ^ 2
def pairB {R : Type*} [CommRing R] (a b x y : R) : R := -2 * ((x + y) * (x * y + a) + 2 * b)
def pairC {R : Type*} [CommRing R] (a b x y : R) : R := (x * y - a) ^ 2 - 4 * b * (x + y)

/-- Univariate Semaev polynomial `Z ↦ S_3(x, y, Z)`. -/
noncomputable def S3Poly {R : Type*} [CommRing R] (a b x y : R) : R[X] :=
  C (pairA x y) * X ^ 2 + C (pairB a b x y) * X + C (pairC a b x y)

theorem S3Poly_eval {R : Type*} [CommRing R] (a b x y z : R) :
    (S3Poly a b x y).eval z = S3eval a b x y z := by
  simp only [S3Poly, S3eval, pairA, pairB, pairC, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma quad_natDegree_le_two {R : Type*} [CommRing R] (c2 c1 c0 : R) :
    (C c2 * X ^ 2 + C c1 * X + C c0).natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [coeff_quad]
  have h0 : d ≠ 0 := by omega
  have h1 : d ≠ 1 := by omega
  have h2 : d ≠ 2 := by omega
  simp [h0, h1, h2]

theorem S3Poly_natDegree_eq_two {K : Type*} [Field K] (a b x y : K) (hxy : x ≠ y) :
    (S3Poly a b x y).natDegree = 2 := by
  have hA : pairA x y ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxy)
  have hle : (S3Poly a b x y).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hc2 : (S3Poly a b x y).coeff 2 ≠ 0 := by
    rw [S3Poly, coeff_quad]; simpa using hA
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc2)

/-- Scalar Semaev `S_4(x1, x2, x3, x4)` defined as the `(2, 2)` Sylvester resultant of
`S3Poly(x1, x2)` and `S3Poly(x3, x4)`. -/
noncomputable def S4eval {R : Type*} [CommRing R] (a b x1 x2 x3 x4 : R) : R :=
  sylvRes (S3Poly a b x1 x2) (S3Poly a b x3 x4) 2 2

theorem S4eval_eq_formula {R : Type*} [CommRing R] (a b x1 x2 x3 x4 : R) :
    S4eval a b x1 x2 x3 x4 =
      (pairA x1 x2 * pairC a b x3 x4 - pairC a b x1 x2 * pairA x3 x4) ^ 2 -
        (pairA x1 x2 * pairB a b x3 x4 - pairB a b x1 x2 * pairA x3 x4) *
        (pairB a b x1 x2 * pairC a b x3 x4 - pairC a b x1 x2 * pairB a b x3 x4) := by
  unfold S4eval S3Poly
  exact sylvRes_two_two (pairA x1 x2) (pairB a b x1 x2) (pairC a b x1 x2)
    (pairA x3 x4) (pairB a b x3 x4) (pairC a b x3 x4)

/-- `S_4` common-root iff over an algebraically closed field `K`, under the explicit
degree-preservation hypotheses `x1 ≠ x2` and `x3 ≠ x4`. -/
theorem S4_eq_zero_iff_common_root {K : Type*} [Field K] [IsAlgClosed K]
    (a b x1 x2 x3 x4 : K) (h12 : x1 ≠ x2) (h34 : x3 ≠ x4) :
    S4eval a b x1 x2 x3 x4 = 0 ↔
      ∃ t : K, S3eval a b x1 x2 t = 0 ∧ S3eval a b x3 x4 t = 0 := by
  unfold S4eval
  rw [sylvRes_eq_zero_iff_exists_common_root (S3Poly a b x1 x2) (S3Poly a b x3 x4) 2 2
    (S3Poly_natDegree_eq_two a b x1 x2 h12) (S3Poly_natDegree_eq_two a b x3 x4 h34)
    (by decide) (by decide)]
  simp only [S3Poly_eval]

/-- Polynomial `t ↦ pairA x3 t`, `pairB a b x3 t`, `pairC a b x3 t` as quadratics in `t`. -/
noncomputable def pairAPoly {R : Type*} [CommRing R] (x3 : R) : R[X] :=
  C (1 : R) * X ^ 2 + C (-2 * x3) * X + C (x3 ^ 2)

noncomputable def pairBPoly {R : Type*} [CommRing R] (a b x3 : R) : R[X] :=
  C (-2 * x3) * X ^ 2 + C (-2 * (x3 ^ 2 + a)) * X + C (-2 * (x3 * a + 2 * b))

noncomputable def pairCPoly {R : Type*} [CommRing R] (a b x3 : R) : R[X] :=
  C (x3 ^ 2) * X ^ 2 + C (-2 * x3 * a - 4 * b) * X + C (a ^ 2 - 4 * b * x3)

/-- Univariate Semaev polynomial `t ↦ S_4(x1, x2, x3, t)` of degree ≤ 4. -/
noncomputable def S4Poly {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R[X] :=
  let A1 := C (pairA x1 x2)
  let B1 := C (pairB a b x1 x2)
  let C1 := C (pairC a b x1 x2)
  let A2 := pairAPoly x3
  let B2 := pairBPoly a b x3
  let C2 := pairCPoly a b x3
  (A1 * C2 - C1 * A2) ^ 2 - (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)

theorem S4Poly_eval {R : Type*} [CommRing R] (a b x1 x2 x3 t : R) :
    (S4Poly a b x1 x2 x3).eval t = S4eval a b x1 x2 x3 t := by
  rw [S4eval_eq_formula]
  have hA2 : (pairAPoly x3).eval t = pairA x3 t := by
    simp [pairAPoly, pairA]; ring
  have hB2 : (pairBPoly a b x3).eval t = pairB a b x3 t := by
    simp [pairBPoly, pairB]; ring
  have hC2 : (pairCPoly a b x3).eval t = pairC a b x3 t := by
    simp [pairCPoly, pairC]; ring
  simp only [S4Poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, hA2, hB2, hC2]

private lemma coeff_mul_four_of_deg_le_two {R : Type*} [CommRing R] (p q : R[X])
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    (p * q).coeff 4 = p.coeff 2 * q.coeff 2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) 4]
  rw [Finset.sum_eq_single 2]
  · intro i hi hne
    have hi_le : i ≤ 4 := by
      have := Finset.mem_range.mp hi; omega
    by_cases hgt : 2 < i
    · have hp0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hp0]
    · have hlt : 2 < 4 - i := by omega
      have hq0 : q.coeff (4 - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hq0]
  · intro habs
    exact absurd (Finset.mem_range.mpr (by decide)) habs

private lemma S4Poly_natDegree_le_four {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    (S4Poly a b x1 x2 x3).natDegree ≤ 4 := by
  have hA : (pairAPoly x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hB : (pairBPoly a b x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hC : (pairCPoly a b x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hmulC : ∀ (c : R) (p : R[X]), p.natDegree ≤ 2 → (C c * p).natDegree ≤ 2 := fun c p hp =>
    (Polynomial.natDegree_C_mul_le c p).trans hp
  have hP : (C (pairA x1 x2) * pairCPoly a b x3 - C (pairC a b x1 x2) * pairAPoly x3).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hC) (hmulC _ _ hA))
  have hQ : (C (pairA x1 x2) * pairBPoly a b x3 - C (pairB a b x1 x2) * pairAPoly x3).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hB) (hmulC _ _ hA))
  have hR : (C (pairB a b x1 x2) * pairCPoly a b x3 - C (pairC a b x1 x2) * pairBPoly a b x3).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hC) (hmulC _ _ hB))
  unfold S4Poly
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [pow_two]; exact Polynomial.natDegree_mul_le.trans (by omega)
  · exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Exact leading coefficient of `S4Poly`: the `t^4` coefficient of `S_4(x1, x2, x3, t)` is
identically `(S_3(a, b, x1, x2, x3))^2`. -/
theorem S4Poly_coeff_four {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    (S4Poly a b x1 x2 x3).coeff 4 = (S3eval a b x1 x2 x3) ^ 2 := by
  have hA : (pairAPoly x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hB : (pairBPoly a b x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hC : (pairCPoly a b x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hmulC : ∀ (c : R) (p : R[X]), p.natDegree ≤ 2 → (C c * p).natDegree ≤ 2 := fun c p hp =>
    (Polynomial.natDegree_C_mul_le c p).trans hp
  let P := C (pairA x1 x2) * pairCPoly a b x3 - C (pairC a b x1 x2) * pairAPoly x3
  let Q := C (pairA x1 x2) * pairBPoly a b x3 - C (pairB a b x1 x2) * pairAPoly x3
  let R' := C (pairB a b x1 x2) * pairCPoly a b x3 - C (pairC a b x1 x2) * pairBPoly a b x3
  have hP : P.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hC) (hmulC _ _ hA))
  have hQ : Q.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hB) (hmulC _ _ hA))
  have hR : R'.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hC) (hmulC _ _ hB))
  have hcA : (pairAPoly x3).coeff 2 = 1 := by rw [pairAPoly, coeff_quad]; simp
  have hcB : (pairBPoly a b x3).coeff 2 = -2 * x3 := by rw [pairBPoly, coeff_quad]; simp
  have hcC : (pairCPoly a b x3).coeff 2 = x3 ^ 2 := by rw [pairCPoly, coeff_quad]; simp
  have hP2 : P.coeff 2 = pairA x1 x2 * x3 ^ 2 - pairC a b x1 x2 := by
    simp [P, Polynomial.coeff_C_mul, hcA, hcC]
  have hQ2 : Q.coeff 2 = pairA x1 x2 * (-2 * x3) - pairB a b x1 x2 := by
    simp [Q, Polynomial.coeff_C_mul, hcA, hcB]
  have hR2 : R'.coeff 2 = pairB a b x1 x2 * x3 ^ 2 - pairC a b x1 x2 * (-2 * x3) := by
    simp [R', Polynomial.coeff_C_mul, hcB, hcC]
  change (P ^ 2 - Q * R').coeff 4 = (S3eval a b x1 x2 x3) ^ 2
  rw [Polynomial.coeff_sub, pow_two, coeff_mul_four_of_deg_le_two P P hP hP,
    coeff_mul_four_of_deg_le_two Q R' hQ hR, hP2, hQ2, hR2]
  unfold S3eval pairA pairB pairC
  ring

/-- Degree preservation for `S4Poly`: `(S4Poly a b x1 x2 x3).natDegree = 4` whenever
`S3eval a b x1 x2 x3 ≠ 0`. -/
theorem S4Poly_natDegree_eq_four {K : Type*} [Field K] (a b x1 x2 x3 : K)
    (hS3 : S3eval a b x1 x2 x3 ≠ 0) :
    (S4Poly a b x1 x2 x3).natDegree = 4 := by
  have hc4 : (S4Poly a b x1 x2 x3).coeff 4 ≠ 0 := by
    rw [S4Poly_coeff_four]
    exact pow_ne_zero 2 hS3
  exact le_antisymm (S4Poly_natDegree_le_four a b x1 x2 x3)
    (Polynomial.le_natDegree_of_ne_zero hc4)

/-- Scalar Semaev `S_5(x1, x2, x3, x4, x5)` defined as the `(4, 2)` Sylvester resultant of
`S4Poly(x1, x2, x3)` and `S3Poly(x4, x5)`. -/
noncomputable def S5eval {R : Type*} [CommRing R] (a b x1 x2 x3 x4 x5 : R) : R :=
  sylvRes (S4Poly a b x1 x2 x3) (S3Poly a b x4 x5) 4 2

/-- One-step `S_5` common-root iff over an algebraically closed field `K`, under the
explicit degree-preservation hypotheses `S3eval a b x1 x2 x3 ≠ 0` and `x4 ≠ x5`. -/
theorem S5_eq_zero_iff_common_root {K : Type*} [Field K] [IsAlgClosed K]
    (a b x1 x2 x3 x4 x5 : K)
    (hS123 : S3eval a b x1 x2 x3 ≠ 0) (h45 : x4 ≠ x5) :
    S5eval a b x1 x2 x3 x4 x5 = 0 ↔
      ∃ t : K, S4eval a b x1 x2 x3 t = 0 ∧ S3eval a b x4 x5 t = 0 := by
  unfold S5eval
  rw [sylvRes_eq_zero_iff_exists_common_root (S4Poly a b x1 x2 x3) (S3Poly a b x4 x5) 4 2
    (S4Poly_natDegree_eq_four a b x1 x2 x3 hS123) (S3Poly_natDegree_eq_two a b x4 x5 h45)
    (by decide) (by decide)]
  simp only [S4Poly_eval, S3Poly_eval]

/-- Full two-step `S_5` common-root chain iff over an algebraically closed field `K`, under
the explicit coordinate and degree-preservation hypotheses `x1 ≠ x2`, `x4 ≠ x5`,
`S3eval a b x1 x2 x3 ≠ 0`, and `S3eval a b x3 x4 x5 ≠ 0`. -/
theorem S5_eq_zero_iff_common_root_chain {K : Type*} [Field K] [IsAlgClosed K]
    (a b x1 x2 x3 x4 x5 : K)
    (h12 : x1 ≠ x2) (h45 : x4 ≠ x5)
    (hS123 : S3eval a b x1 x2 x3 ≠ 0) (hS345 : S3eval a b x3 x4 x5 ≠ 0) :
    S5eval a b x1 x2 x3 x4 x5 = 0 ↔
      ∃ s t : K,
        S3eval a b x1 x2 s = 0 ∧ S3eval a b x3 t s = 0 ∧ S3eval a b x4 x5 t = 0 := by
  rw [S5_eq_zero_iff_common_root a b x1 x2 x3 x4 x5 hS123 h45]
  constructor
  · rintro ⟨t, hS4, hS3t⟩
    have h3t : x3 ≠ t := by
      intro heq
      subst heq
      have hsym : S3eval a b x4 x5 x3 = S3eval a b x3 x4 x5 := by
        rw [S3eval_symm_xz, S3eval_symm_yz]
      rw [hsym] at hS3t
      exact hS345 hS3t
    obtain ⟨s, hs1, hs2⟩ := (S4_eq_zero_iff_common_root a b x1 x2 x3 t h12 h3t).mp hS4
    exact ⟨s, t, hs1, hs2, hS3t⟩
  · rintro ⟨s, t, hs1, hs2, hS3t⟩
    have h3t : x3 ≠ t := by
      intro heq
      subst heq
      have hsym : S3eval a b x4 x5 x3 = S3eval a b x3 x4 x5 := by
        rw [S3eval_symm_xz, S3eval_symm_yz]
      rw [hsym] at hS3t
      exact hS345 hS3t
    exact ⟨t, (S4_eq_zero_iff_common_root a b x1 x2 x3 t h12 h3t).mpr ⟨s, hs1, hs2⟩, hS3t⟩

end SemaevChain

/-! ## Section 3: Affine short-Weierstrass point-sum / signed-sum bridge -/

section AffineBridge

/-- Generic short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Signed point helper: `true ↦ P`, `false ↦ -P`. -/
def signedPt {G : Type*} [AddCommGroup G] (s : Bool) (P : G) : G :=
  if s then P else -P

@[simp] private lemma signedPt_true {G : Type*} [AddCommGroup G] (P : G) :
    signedPt true P = P := rfl

@[simp] private lemma signedPt_false {G : Type*} [AddCommGroup G] (P : G) :
    signedPt false P = -P := rfl

private lemma shortCurve_equation_iff {F : Type*} [Field F] (a b x y : F) :
    Affine.Equation (shortCurve F a b) x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp [shortCurve]

private lemma shortCurve_negY {F : Type*} [Field F] (a b x y : F) :
    Affine.negY (shortCurve F a b) x y = -y := by
  simp [shortCurve, Affine.negY]

/-- Master chord factorization of `S_3`: for two points `(x1, y1)`, `(x2, y2)` on
`y^2 = x^3 + a x + b` with `x1 ≠ x2`,
`S_3(a, b, x1, x2, z) = (x1 - x2)^2 * (z - x(P1 + P2)) * (z - x(P1 - P2))`. -/
theorem S3eval_factor_addX {F : Type*} [Field F] [DecidableEq F]
    (a b x1 y1 x2 y2 z : F)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hx : x1 ≠ x2) :
    let W := shortCurve F a b
    S3eval a b x1 x2 z =
      (x1 - x2) ^ 2 *
        (z - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2)) *
        (z - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2))) := by
  intro W
  have hx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hs1 : Affine.slope W x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
    Affine.slope_of_X_ne hx
  have hs2 : Affine.slope W x1 x2 y1 (-y2) = (y1 + y2) / (x1 - x2) := by
    rw [Affine.slope_of_X_ne hx]
    have : y1 - -y2 = y1 + y2 := by ring
    rw [this]
  rw [hs1, hs2]
  simp only [Affine.addX, W, shortCurve, zero_mul, add_zero, sub_zero, S3eval]
  field_simp [hx']
  have h1' : y1 ^ 4 = (x1 ^ 3 + a * x1 + b) ^ 2 := by
    calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
      _ = (x1 ^ 3 + a * x1 + b) ^ 2 := by rw [h1]
  have h2' : y2 ^ 4 = (x2 ^ 3 + a * x2 + b) ^ 2 := by
    calc y2 ^ 4 = (y2 ^ 2) ^ 2 := by ring
      _ = (x2 ^ 3 + a * x2 + b) ^ 2 := by rw [h2]
  ring_nf
  rw [h1', h2', h1, h2]
  ring

/-- Master tangent/doubling factorization of `S_3`: for a point `(x1, y1)` on
`y^2 = x^3 + a x + b` with `2 * y1 ≠ 0`,
`S_3(a, b, x1, x1, z) = -(4 * y1^2) * (z - x([2]P1))`. -/
theorem S3eval_factor_doubleX {F : Type*} [Field F] [DecidableEq F]
    (a b x1 y1 z : F)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hy : 2 * y1 ≠ 0) :
    let W := shortCurve F a b
    S3eval a b x1 x1 z =
      -(4 * y1 ^ 2) * (z - Affine.addX W x1 x1 (Affine.slope W x1 x1 y1 y1)) := by
  intro W
  have hy_neg : y1 ≠ Affine.negY W x1 y1 := by
    rw [shortCurve_negY]
    intro h
    apply hy
    linear_combination h
  have hs : Affine.slope W x1 x1 y1 y1 = (3 * x1 ^ 2 + a) / (2 * y1) := by
    rw [Affine.slope_of_Y_ne rfl hy_neg]
    simp [W, shortCurve, Affine.negY]
    ring
  rw [hs]
  simp only [Affine.addX, W, shortCurve, zero_mul, add_zero, sub_zero, S3eval]
  have h2ne : (2 : F) ≠ 0 := left_ne_zero_of_mul hy
  have hy1ne : y1 ≠ 0 := right_ne_zero_of_mul hy
  field_simp [h2ne, hy1ne]
  ring_nf
  rw [h1]
  ring

private lemma affine_point_eq_or_neg_of_x_eq {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 : F}
    {h1 : Affine.Nonsingular (shortCurve F a b) x1 y1}
    {h2 : Affine.Nonsingular (shortCurve F a b) x2 y2}
    (hx : x1 = x2) :
    Affine.Point.some x1 y1 h1 = Affine.Point.some x2 y2 h2 ∨
      Affine.Point.some x1 y1 h1 = -Affine.Point.some x2 y2 h2 := by
  subst hx
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have heq2 : y2 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y2).mp h2.1
  have hdiff : (y1 - y2) * (y1 + y2) = 0 := by linear_combination heq1 - heq2
  rcases mul_eq_zero.mp hdiff with hminus | hplus
  · left
    have hy : y1 = y2 := sub_eq_zero.mp hminus
    subst hy; rfl
  · right
    have hy : y1 = -y2 := by linear_combination hplus
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [shortCurve, hy]⟩

private lemma affine_point_x_eq_of_eq_or_neg {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 : F}
    {h1 : Affine.Nonsingular (shortCurve F a b) x1 y1}
    {h2 : Affine.Nonsingular (shortCurve F a b) x2 y2}
    (h : Affine.Point.some x1 y1 h1 = Affine.Point.some x2 y2 h2 ∨
      Affine.Point.some x1 y1 h1 = -Affine.Point.some x2 y2 h2) :
    x1 = x2 := by
  rcases h with h | h
  · exact (Affine.Point.some.inj h).1
  · rw [Affine.Point.neg_some] at h
    exact (Affine.Point.some.inj h).1

/-- Exact affine signed-sum bridge to `S_3` (distinct x-coordinates): for three affine points
`P1 = (x1, y1)`, `P2 = (x2, y2)`, `P3 = (x3, y3)` on `shortCurve F a b` with `x1 ≠ x2`,
`S_3(a, b, x1, x2, x3) = 0` iff `P1 + (±P2) + (±P3) = 0` in the affine elliptic curve group. -/
theorem S3eval_eq_zero_iff_signed_sum_points {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 x3 y3 : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2 : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (hx : x1 ≠ x2) :
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2
    let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
    S3eval a b x1 x2 x3 = 0 ↔
      ∃ s2 s3 : Bool, P1 + signedPt s2 P2 + signedPt s3 P3 = 0 := by
  intro P1 P2 P3
  let W := shortCurve F a b
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have heq2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b := (shortCurve_equation_iff a b x2 y2).mp h2.1
  have hfac := S3eval_factor_addX a b x1 y1 x2 y2 x3 heq1 heq2 hx
  have hne : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  have hnot_opp1 : ¬ (x1 = x2 ∧ y1 = Affine.negY W x2 y2) := fun h => hx h.1
  have hnot_opp2 : ¬ (x1 = x2 ∧ y1 = Affine.negY W x2 (-y2)) := fun h => hx h.1
  have hP12_pos : P1 + P2 = Affine.Point.some
      (Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2))
      (Affine.addY W x1 x2 y1 (Affine.slope W x1 x2 y1 y2))
      (Affine.nonsingular_add h1 h2 hnot_opp1) :=
    Affine.Point.add_some hnot_opp1
  have hneg2_ns : Affine.Nonsingular W x2 (-y2) := by
    have hneg := (Affine.nonsingular_neg (W' := W) (x := x2) (y := y2)).mpr h2
    simpa [W, shortCurve] using hneg
  have hnegP2 : -P2 = Affine.Point.some x2 (-y2) hneg2_ns := by
    dsimp only [P2]
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [shortCurve]⟩
  have hP12_neg : P1 + (-P2) = Affine.Point.some
      (Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2)))
      (Affine.addY W x1 x2 y1 (Affine.slope W x1 x2 y1 (-y2)))
      (Affine.nonsingular_add h1 hneg2_ns hnot_opp2) := by
    rw [hnegP2]
    exact Affine.Point.add_some hnot_opp2
  constructor
  · intro hS3
    rw [hfac] at hS3
    have hprod0 : (x3 - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2)) *
        (x3 - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2))) = 0 := by
      have hmul : (x1 - x2) ^ 2 *
          ((x3 - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2)) *
           (x3 - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2)))) = 0 := by
        simpa [mul_assoc] using hS3
      exact (mul_eq_zero.mp hmul).resolve_left hne
    rcases mul_eq_zero.mp hprod0 with hpos | hneg
    · have hx3 : Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2) = x3 :=
        (sub_eq_zero.mp hpos).symm
      rcases affine_point_eq_or_neg_of_x_eq
          (h1 := Affine.nonsingular_add h1 h2 hnot_opp1) (h2 := h3) hx3 with hEq | hNeg
      · refine ⟨true, false, ?_⟩
        simp only [signedPt_true, signedPt_false]
        rw [hP12_pos, hEq, add_neg_cancel]
      · refine ⟨true, true, ?_⟩
        simp only [signedPt_true]
        rw [hP12_pos, hNeg, neg_add_cancel]
    · have hx3 : Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2)) = x3 :=
        (sub_eq_zero.mp hneg).symm
      rcases affine_point_eq_or_neg_of_x_eq
          (h1 := Affine.nonsingular_add h1 hneg2_ns hnot_opp2)
          (h2 := h3) hx3 with hEq | hNeg
      · refine ⟨false, false, ?_⟩
        simp only [signedPt_false]
        rw [hP12_neg, hEq, add_neg_cancel]
      · refine ⟨false, true, ?_⟩
        simp only [signedPt_false, signedPt_true]
        rw [hP12_neg, hNeg, neg_add_cancel]
  · rintro ⟨s2, s3, hsum⟩
    rw [hfac]
    cases s2
    · simp only [signedPt_false] at hsum
      have hrel : P1 + -P2 = P3 ∨ P1 + -P2 = -P3 := by
        cases s3
        · left; simp only [signedPt_false] at hsum
          exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)
        · right; simp only [signedPt_true] at hsum
          exact eq_neg_of_add_eq_zero_left hsum
      rw [hP12_neg] at hrel
      have hx_eq : Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2)) = x3 :=
        affine_point_x_eq_of_eq_or_neg hrel
      rw [hx_eq, sub_self, mul_zero]
    · simp only [signedPt_true] at hsum
      have hrel : P1 + P2 = P3 ∨ P1 + P2 = -P3 := by
        cases s3
        · left; simp only [signedPt_false] at hsum
          exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)
        · right; simp only [signedPt_true] at hsum
          exact eq_neg_of_add_eq_zero_left hsum
      rw [hP12_pos] at hrel
      have hx_eq : Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2) = x3 :=
        affine_point_x_eq_of_eq_or_neg hrel
      rw [hx_eq, sub_self, mul_zero, zero_mul]

/-- Exact affine signed-sum bridge to `S_3` (doubling case `P1 = P2`, `2 * y1 ≠ 0`):
`S_3(a, b, x1, x1, x3) = 0` iff `P1 + P1 + (±P3) = 0`. -/
theorem S3eval_eq_zero_iff_signed_double_points {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x3 y3 : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (hy : 2 * y1 ≠ 0) :
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
    S3eval a b x1 x1 x3 = 0 ↔
      ∃ s3 : Bool, P1 + P1 + signedPt s3 P3 = 0 := by
  intro P1 P3
  let W := shortCurve F a b
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have hfac := S3eval_factor_doubleX a b x1 y1 x3 heq1 hy
  have h4y_ne : -(4 * y1 ^ 2) ≠ 0 := by
    have : (2 * y1) ^ 2 = 4 * y1 ^ 2 := by ring
    rw [neg_ne_zero, ← this]
    exact pow_ne_zero 2 hy
  have hnot_opp : ¬ (x1 = x1 ∧ y1 = Affine.negY W x1 y1) := by
    intro h
    rw [shortCurve_negY] at h
    apply hy
    linear_combination h.2
  have hP11 : P1 + P1 = Affine.Point.some
      (Affine.addX W x1 x1 (Affine.slope W x1 x1 y1 y1))
      (Affine.addY W x1 x1 y1 (Affine.slope W x1 x1 y1 y1))
      (Affine.nonsingular_add h1 h1 hnot_opp) :=
    Affine.Point.add_some hnot_opp
  constructor
  · intro hS3
    rw [hfac] at hS3
    have hx3 : Affine.addX W x1 x1 (Affine.slope W x1 x1 y1 y1) = x3 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hS3).resolve_left h4y_ne)).symm
    rcases affine_point_eq_or_neg_of_x_eq
        (h1 := Affine.nonsingular_add h1 h1 hnot_opp) (h2 := h3) hx3 with hEq | hNeg
    · refine ⟨false, ?_⟩
      simp only [signedPt_false]
      rw [hP11, hEq, add_neg_cancel]
    · refine ⟨true, ?_⟩
      simp only [signedPt_true]
      rw [hP11, hNeg, neg_add_cancel]
  · rintro ⟨s3, hsum⟩
    rw [hfac]
    have hrel : P1 + P1 = P3 ∨ P1 + P1 = -P3 := by
      cases s3
      · left; simp only [signedPt_false] at hsum
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)
      · right; simp only [signedPt_true] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
    rw [hP11] at hrel
    have hx_eq : Affine.addX W x1 x1 (Affine.slope W x1 x1 y1 y1) = x3 :=
      affine_point_x_eq_of_eq_or_neg hrel
    rw [hx_eq, sub_self, mul_zero]

/-- Over an algebraically closed field `K` and a nonsingular short Weierstrass curve
`shortCurve K a b`, every `x : K` lifts to an affine point `(x, y)` on the curve. -/
theorem exists_affine_point_of_x {K : Type*} [Field K] [IsAlgClosed K]
    (a b : K) (hΔ : (shortCurve K a b).Δ ≠ 0) (x : K) :
    ∃ y : K, Affine.Nonsingular (shortCurve K a b) x y := by
  let p : K[X] := X ^ 2 - C (x ^ 3 + a * x + b)
  have hnat : p.natDegree = 2 := natDegree_X_pow_sub_C (a := x ^ 3 + a * x + b)
  have hdeg : p.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hdeg
  have hy_eq : y ^ 2 = x ^ 3 + a * x + b := by
    have : p.eval y = 0 := Polynomial.IsRoot.def.mp hy
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact sub_eq_zero.mp this
  refine ⟨y, (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_⟩
  exact (shortCurve_equation_iff a b x y).mpr hy_eq

/-- Signed-sum `iff` criterion for `S_3` over an algebraically closed field `K`:
for `x1 ≠ x2` on a nonsingular curve `shortCurve K a b`, `S_3(a, b, x1, x2, x3) = 0` iff
there exist affine points `P1, P2, P3` above `x1, x2, x3` with a signed sum relation
`P1 + (±P2) + (±P3) = 0`. -/
theorem S3_eq_zero_iff_exists_signed_sum_algClosed {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] (a b : K) (hΔ : (shortCurve K a b).Δ ≠ 0)
    (x1 x2 x3 : K) (h12 : x1 ≠ x2) :
    S3eval a b x1 x2 x3 = 0 ↔
      ∃ (y1 y2 y3 : K)
        (h1 : Affine.Nonsingular (shortCurve K a b) x1 y1)
        (h2 : Affine.Nonsingular (shortCurve K a b) x2 y2)
        (h3 : Affine.Nonsingular (shortCurve K a b) x3 y3)
        (s2 s3 : Bool),
        Affine.Point.some x1 y1 h1 +
          signedPt s2 (Affine.Point.some x2 y2 h2) +
          signedPt s3 (Affine.Point.some x3 y3 h3) = 0 := by
  constructor
  · intro hS3
    obtain ⟨y1, h1⟩ := exists_affine_point_of_x a b hΔ x1
    obtain ⟨y2, h2⟩ := exists_affine_point_of_x a b hΔ x2
    obtain ⟨y3, h3⟩ := exists_affine_point_of_x a b hΔ x3
    obtain ⟨s2, s3, hsum⟩ := (S3eval_eq_zero_iff_signed_sum_points h1 h2 h3 h12).mp hS3
    exact ⟨y1, y2, y3, h1, h2, h3, s2, s3, hsum⟩
  · rintro ⟨y1, y2, y3, h1, h2, h3, s2, s3, hsum⟩
    exact (S3eval_eq_zero_iff_signed_sum_points h1 h2 h3 h12).mpr ⟨s2, s3, hsum⟩

private lemma signedPt_elim {G : Type*} [AddCommGroup G] (A B C Q : G)
    (e1 e2 sC : Bool)
    (h1 : A + signedPt e1 Q = 0)
    (h2 : B + signedPt sC C + signedPt e2 Q = 0) :
    ∃ sB sC' : Bool, A + signedPt sB B + signedPt sC' C = 0 := by
  cases e1 <;> cases e2
  · refine ⟨false, !sC, ?_⟩
    simp only [signedPt_false] at h1 h2 ⊢
    cases sC <;> simp only [Bool.not_false, Bool.not_true, signedPt_true, signedPt_false] at h2 ⊢
    · have hA : A = Q := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
      have hB : B + -C = Q := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h2)
      calc A + -B + C = Q + (-B + C) := by rw [hA]; abel
        _ = (B + -C) + (-B + C) := by rw [hB]
        _ = 0 := by abel
    · have hA : A = Q := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
      have hB : B + C = Q := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h2)
      calc A + -B + -C = Q + (-B + -C) := by rw [hA]; abel
        _ = (B + C) + (-B + -C) := by rw [hB]
        _ = 0 := by abel
  · refine ⟨true, sC, ?_⟩
    simp only [signedPt_false, signedPt_true] at h1 h2 ⊢
    have hc := congrArg₂ (· + ·) h1 h2
    calc A + B + signedPt sC C = (A + -Q) + (B + signedPt sC C + Q) := by abel
      _ = 0 + 0 := hc
      _ = 0 := add_zero 0
  · refine ⟨true, sC, ?_⟩
    simp only [signedPt_false, signedPt_true] at h1 h2 ⊢
    have hc := congrArg₂ (· + ·) h1 h2
    calc A + B + signedPt sC C = (A + Q) + (B + signedPt sC C + -Q) := by abel
      _ = 0 + 0 := hc
      _ = 0 := add_zero 0
  · refine ⟨false, !sC, ?_⟩
    simp only [signedPt_true, signedPt_false] at h1 h2 ⊢
    cases sC <;> simp only [Bool.not_false, Bool.not_true, signedPt_true, signedPt_false] at h2 ⊢
    · have hA : A = -Q := eq_neg_of_add_eq_zero_left h1
      have hB : B + -C = -Q := eq_neg_of_add_eq_zero_left h2
      calc A + -B + C = -Q + (-B + C) := by rw [hA]; abel
        _ = (B + -C) + (-B + C) := by rw [hB]
        _ = 0 := by abel
    · have hA : A = -Q := eq_neg_of_add_eq_zero_left h1
      have hB : B + C = -Q := eq_neg_of_add_eq_zero_left h2
      calc A + -B + -C = -Q + (-B + -C) := by rw [hA]; abel
        _ = (B + C) + (-B + -C) := by rw [hB]
        _ = 0 := by abel

/-- Four-point signed-sum implication from `S_4 = 0` over an algebraically closed field `K`:
combining `S4_eq_zero_iff_common_root` with the `S_3` affine signed-sum bridge. -/
theorem S4_eq_zero_imp_exists_signed_sum_algClosed {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] (a b : K) (hΔ : (shortCurve K a b).Δ ≠ 0)
    (x1 x2 x3 x4 : K) (h12 : x1 ≠ x2) (h34 : x3 ≠ x4)
    (hS4 : S4eval a b x1 x2 x3 x4 = 0) :
    ∃ (y1 y2 y3 y4 : K)
      (h1 : Affine.Nonsingular (shortCurve K a b) x1 y1)
      (h2 : Affine.Nonsingular (shortCurve K a b) x2 y2)
      (h3 : Affine.Nonsingular (shortCurve K a b) x3 y3)
      (h4 : Affine.Nonsingular (shortCurve K a b) x4 y4)
      (s2 s3 s4 : Bool),
      Affine.Point.some x1 y1 h1 +
        signedPt s2 (Affine.Point.some x2 y2 h2) +
        signedPt s3 (Affine.Point.some x3 y3 h3) +
        signedPt s4 (Affine.Point.some x4 y4 h4) = 0 := by
  obtain ⟨t, hS3_12, hS3_34⟩ := (S4_eq_zero_iff_common_root a b x1 x2 x3 x4 h12 h34).mp hS4
  obtain ⟨y1, h1⟩ := exists_affine_point_of_x a b hΔ x1
  obtain ⟨y2, h2⟩ := exists_affine_point_of_x a b hΔ x2
  obtain ⟨y3, h3⟩ := exists_affine_point_of_x a b hΔ x3
  obtain ⟨y4, h4⟩ := exists_affine_point_of_x a b hΔ x4
  obtain ⟨yt, ht⟩ := exists_affine_point_of_x a b hΔ t
  let P1 : Affine.Point (shortCurve K a b) := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point (shortCurve K a b) := Affine.Point.some x2 y2 h2
  let P3 : Affine.Point (shortCurve K a b) := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point (shortCurve K a b) := Affine.Point.some x4 y4 h4
  let Q : Affine.Point (shortCurve K a b) := Affine.Point.some t yt ht
  obtain ⟨s2, st1, hsum1⟩ := (S3eval_eq_zero_iff_signed_sum_points h1 h2 ht h12).mp hS3_12
  obtain ⟨s4', st2, hsum2⟩ := (S3eval_eq_zero_iff_signed_sum_points h3 h4 ht h34).mp hS3_34
  obtain ⟨s3, s4, hfin⟩ := signedPt_elim (P1 + signedPt s2 P2) P3 P4 Q st1 st2 s4' hsum1 hsum2
  exact ⟨y1, y2, y3, y4, h1, h2, h3, h4, s2, s3, s4, hfin⟩

/-- Converse four-point signed-sum bridge over ANY field `F`: if four affine points satisfy
`P1 + s2*P2 + s3*P3 + s4*P4 = 0` with `x1 ≠ x2`, `x3 ≠ x4` and affine partial sum
`P1 + s2*P2 = some t yt ht`, then `S4eval a b x1 x2 x3 x4 = 0`. -/
theorem S4_eq_zero_of_signed_sum_with_affine_mid {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 x3 y3 x4 y4 t yt : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2 : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurve F a b) x4 y4)
    (ht : Affine.Nonsingular (shortCurve F a b) t yt)
    (h12 : x1 ≠ x2) (h34 : x3 ≠ x4) (s2 s3 s4 : Bool)
    (hmid : Affine.Point.some x1 y1 h1 + signedPt s2 (Affine.Point.some x2 y2 h2) =
      Affine.Point.some t yt ht)
    (hsum : Affine.Point.some x1 y1 h1 + signedPt s2 (Affine.Point.some x2 y2 h2) +
      signedPt s3 (Affine.Point.some x3 y3 h3) + signedPt s4 (Affine.Point.some x4 y4 h4) = 0) :
    S4eval a b x1 x2 x3 x4 = 0 := by
  let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2
  let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point (shortCurve F a b) := Affine.Point.some x4 y4 h4
  let Q : Affine.Point (shortCurve F a b) := Affine.Point.some t yt ht
  have hS3_12 : S3eval a b x1 x2 t = 0 := by
    refine (S3eval_eq_zero_iff_signed_sum_points h1 h2 ht h12).mpr ⟨s2, false, ?_⟩
    simp only [signedPt_false]
    rw [hmid, add_neg_cancel]
  have hS3_34 : S3eval a b x3 x4 t = 0 := by
    rw [hmid] at hsum
    cases s3
    · refine (S3eval_eq_zero_iff_signed_sum_points h3 h4 ht h34).mpr ⟨!s4, false, ?_⟩
      simp only [signedPt_false] at hsum ⊢
      cases s4 <;> simp only [Bool.not_false, Bool.not_true, signedPt_true, signedPt_false] at hsum ⊢
      · have hneg := congrArg Neg.neg hsum; rw [neg_zero] at hneg
        calc P3 + P4 + -Q = -(Q + -P3 + -P4) := by abel
          _ = 0 := hneg
      · have hneg := congrArg Neg.neg hsum; rw [neg_zero] at hneg
        calc P3 + -P4 + -Q = -(Q + -P3 + P4) := by abel
          _ = 0 := hneg
    · refine (S3eval_eq_zero_iff_signed_sum_points h3 h4 ht h34).mpr ⟨s4, true, ?_⟩
      simp only [signedPt_true] at hsum ⊢
      calc P3 + signedPt s4 P4 + Q = Q + P3 + signedPt s4 P4 := by abel
        _ = 0 := hsum
  unfold S4eval
  exact sylvRes_eq_zero_of_common_root (S3Poly a b x1 x2) (S3Poly a b x3 x4) 2 2
    (S3Poly_natDegree_eq_two a b x1 x2 h12).le (S3Poly_natDegree_eq_two a b x3 x4 h34).le
    (by decide) (by rw [S3Poly_eval]; exact hS3_12) (by rw [S3Poly_eval]; exact hS3_34)

/-- Five-point signed-sum implication from `S_5 = 0` over an algebraically closed field `K`:
combining `S5_eq_zero_iff_common_root_chain` with the `S_3` affine signed-sum bridge. -/
theorem S5_eq_zero_imp_exists_signed_sum_algClosed {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] (a b : K) (hΔ : (shortCurve K a b).Δ ≠ 0)
    (x1 x2 x3 x4 x5 : K)
    (h12 : x1 ≠ x2) (h45 : x4 ≠ x5)
    (hS123 : S3eval a b x1 x2 x3 ≠ 0) (hS345 : S3eval a b x3 x4 x5 ≠ 0)
    (hS5 : S5eval a b x1 x2 x3 x4 x5 = 0) :
    ∃ (y1 y2 y3 y4 y5 : K)
      (h1 : Affine.Nonsingular (shortCurve K a b) x1 y1)
      (h2 : Affine.Nonsingular (shortCurve K a b) x2 y2)
      (h3 : Affine.Nonsingular (shortCurve K a b) x3 y3)
      (h4 : Affine.Nonsingular (shortCurve K a b) x4 y4)
      (h5 : Affine.Nonsingular (shortCurve K a b) x5 y5)
      (s2 s3 s4 s5 : Bool),
      Affine.Point.some x1 y1 h1 +
        signedPt s2 (Affine.Point.some x2 y2 h2) +
        signedPt s3 (Affine.Point.some x3 y3 h3) +
        signedPt s4 (Affine.Point.some x4 y4 h4) +
        signedPt s5 (Affine.Point.some x5 y5 h5) = 0 := by
  obtain ⟨s, t, hS3_12, hS3_3t, hS3_45⟩ :=
    (S5_eq_zero_iff_common_root_chain a b x1 x2 x3 x4 x5 h12 h45 hS123 hS345).mp hS5
  have h3t : x3 ≠ t := by
    intro heq; subst heq
    have hsym : S3eval a b x4 x5 x3 = S3eval a b x3 x4 x5 := by
      rw [S3eval_symm_xz, S3eval_symm_yz]
    rw [hsym] at hS3_45
    exact hS345 hS3_45
  obtain ⟨y1, h1⟩ := exists_affine_point_of_x a b hΔ x1
  obtain ⟨y2, h2⟩ := exists_affine_point_of_x a b hΔ x2
  obtain ⟨y3, h3⟩ := exists_affine_point_of_x a b hΔ x3
  obtain ⟨y4, h4⟩ := exists_affine_point_of_x a b hΔ x4
  obtain ⟨y5, h5⟩ := exists_affine_point_of_x a b hΔ x5
  obtain ⟨ys, hs⟩ := exists_affine_point_of_x a b hΔ s
  obtain ⟨yt, ht⟩ := exists_affine_point_of_x a b hΔ t
  let P1 : Affine.Point (shortCurve K a b) := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point (shortCurve K a b) := Affine.Point.some x2 y2 h2
  let P3 : Affine.Point (shortCurve K a b) := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point (shortCurve K a b) := Affine.Point.some x4 y4 h4
  let P5 : Affine.Point (shortCurve K a b) := Affine.Point.some x5 y5 h5
  let Qs : Affine.Point (shortCurve K a b) := Affine.Point.some s ys hs
  let Qt : Affine.Point (shortCurve K a b) := Affine.Point.some t yt ht
  obtain ⟨s2, es1, hsum1⟩ := (S3eval_eq_zero_iff_signed_sum_points h1 h2 hs h12).mp hS3_12
  obtain ⟨et1, es2, hsum2⟩ := (S3eval_eq_zero_iff_signed_sum_points h3 ht hs h3t).mp hS3_3t
  obtain ⟨s5', et2, hsum3⟩ := (S3eval_eq_zero_iff_signed_sum_points h4 h5 ht h45).mp hS3_45
  obtain ⟨σ3, σt, h123⟩ := signedPt_elim (P1 + signedPt s2 P2) P3 Qt Qs es1 es2 et1 hsum1 hsum2
  obtain ⟨s4, s5, hfin⟩ :=
    signedPt_elim (P1 + signedPt s2 P2 + signedPt σ3 P3) P4 P5 Qt σt et2 s5' h123 hsum3
  exact ⟨y1, y2, y3, y4, y5, h1, h2, h3, h4, h5, s2, σ3, s4, s5, hfin⟩

/-- Converse five-point signed-sum bridge over ANY field `F`: if five affine points satisfy
`P1 + s2*P2 + s3*P3 + s4*P4 + s5*P5 = 0` with `x1 ≠ x2`, `x4 ≠ x5`, affine partial sums
`P1 + s2*P2 = some s ys hs` and `s4*P4 + s5*P5 = some t yt ht` with `x3 ≠ t`, then
`S5eval a b x1 x2 x3 x4 x5 = 0`. -/
theorem S5_eq_zero_of_signed_sum_with_affine_mids {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 s ys t yt : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2 : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurve F a b) x4 y4)
    (h5 : Affine.Nonsingular (shortCurve F a b) x5 y5)
    (hs : Affine.Nonsingular (shortCurve F a b) s ys)
    (ht : Affine.Nonsingular (shortCurve F a b) t yt)
    (h12 : x1 ≠ x2) (h3t : x3 ≠ t) (h45 : x4 ≠ x5) (s2 s3 s4 s5 : Bool)
    (hmid12 : Affine.Point.some x1 y1 h1 + signedPt s2 (Affine.Point.some x2 y2 h2) =
      Affine.Point.some s ys hs)
    (hmid45 : signedPt s4 (Affine.Point.some x4 y4 h4) +
      signedPt s5 (Affine.Point.some x5 y5 h5) = Affine.Point.some t yt ht)
    (hsum : Affine.Point.some x1 y1 h1 + signedPt s2 (Affine.Point.some x2 y2 h2) +
      signedPt s3 (Affine.Point.some x3 y3 h3) + signedPt s4 (Affine.Point.some x4 y4 h4) +
      signedPt s5 (Affine.Point.some x5 y5 h5) = 0) :
    S5eval a b x1 x2 x3 x4 x5 = 0 := by
  let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2
  let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point (shortCurve F a b) := Affine.Point.some x4 y4 h4
  let P5 : Affine.Point (shortCurve F a b) := Affine.Point.some x5 y5 h5
  let Qs : Affine.Point (shortCurve F a b) := Affine.Point.some s ys hs
  let Qt : Affine.Point (shortCurve F a b) := Affine.Point.some t yt ht
  have hS4_t : S4eval a b x1 x2 x3 t = 0 := by
    have h4sum : P1 + signedPt s2 P2 + signedPt s3 P3 + signedPt true Qt = 0 := by
      simp only [signedPt_true]
      calc P1 + signedPt s2 P2 + signedPt s3 P3 + Qt
          = P1 + signedPt s2 P2 + signedPt s3 P3 + (signedPt s4 P4 + signedPt s5 P5) := by
            rw [hmid45]
        _ = P1 + signedPt s2 P2 + signedPt s3 P3 + signedPt s4 P4 + signedPt s5 P5 := by abel
        _ = 0 := hsum
    exact S4_eq_zero_of_signed_sum_with_affine_mid h1 h2 h3 ht hs h12 h3t s2 s3 true hmid12 h4sum
  have hS3_45 : S3eval a b x4 x5 t = 0 := by
    cases s4
    · refine (S3eval_eq_zero_iff_signed_sum_points h4 h5 ht h45).mpr ⟨!s5, true, ?_⟩
      simp only [signedPt_false, signedPt_true] at hmid45 ⊢
      cases s5 <;> simp only [Bool.not_false, Bool.not_true, signedPt_true, signedPt_false] at hmid45 ⊢
      · calc P4 + P5 + Qt = P4 + P5 + (-P4 + -P5) := by rw [hmid45]
          _ = 0 := by abel
      · calc P4 + -P5 + Qt = P4 + -P5 + (-P4 + P5) := by rw [hmid45]
          _ = 0 := by abel
    · refine (S3eval_eq_zero_iff_signed_sum_points h4 h5 ht h45).mpr ⟨s5, false, ?_⟩
      simp only [signedPt_true, signedPt_false] at hmid45 ⊢
      rw [hmid45, add_neg_cancel]
  unfold S5eval
  exact sylvRes_eq_zero_of_common_root (S4Poly a b x1 x2 x3) (S3Poly a b x4 x5) 4 2
    (S4Poly_natDegree_le_four a b x1 x2 x3) (S3Poly_natDegree_eq_two a b x4 x5 h45).le
    (by decide) (by rw [S4Poly_eval]; exact hS4_t) (by rw [S3Poly_eval]; exact hS3_45)

end AffineBridge

end SemaevBridge
