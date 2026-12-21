import Mathlib

/-!
# Van der Corput's Inequality (1931) & Weyl's Arbitrary-Degree Polynomial Differencing Theorem (1916)

A 100%-from-scratch Lean 4 + Mathlib formalization of Weyl differencing and exponential-sum
cancellation for polynomials of arbitrary degree:

1. **Van der Corput's Fundamental Exponential-Sum Inequality (1931)** (`van_der_corput_inequality`):
   Exact shifted-window Cauchy–Schwarz inequality for arbitrary unit-modulus sequences `z : ℕ → ℂ`.
2. **Van der Corput's Difference Theorem for Weyl Sums (1931)** (`van_der_corput_weyl_sums`,
   `van_der_corput_weyl_all`): Vanishing of all shifted difference exponential averages
   `n ↦ x (n + h) - x n` (`h ≥ 1`) forces vanishing of the Weyl exponential average of `x`.
3. **Exact Polynomial Forward-Difference Degree-Drop & Leading-Coefficient Identity**
   (`polyDiff_natDegree`, `polyDiff_leadingCoeff`): For any real polynomial `P` of degree `d ≥ 2`
   and shift `h ≥ 1`, `Δ_h P (X) = P (X + h) - P (X)` has exact degree `d - 1` and exact leading
   coefficient `d * h * P.leadingCoeff` (preserving irrationality).
4. **Weyl's Arbitrary-Degree Polynomial Exponential-Sum Theorem (1916)**
   (`weyl_polynomial_exp_sum_tendsto`, `weyl_monomial_exp_sum_tendsto`,
   `weyl_quadratic_exp_sum_tendsto`): For EVERY polynomial `P ∈ ℝ[X]` of ANY degree `d ≥ 1` with
   irrational leading coefficient and every nonzero integer `m ≠ 0`,
   `(1 / N) ∑_{n < N} exp(2π i m P(n)) → 0` as `N → ∞`, proved by induction on `d` via
   Van der Corput / Weyl differencing.
-/

open Filter Topology

namespace VanDerCorputWeylDifferencing

/-! ## Section 1: Additive Character `e(t)` & Linear Irrational Weyl Sums -/

/-- Additive circle character `e(t) = exp(2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Weyl exponential average `(1 / N) * ∑_{n < N} e(m * x n)`. -/
noncomputable def weylSum (x : ℕ → ℝ) (m : ℤ) (N : ℕ) : ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.range N, eChar ((m : ℝ) * x n)

lemma eChar_zero : eChar 0 = 1 := by simp [eChar]

lemma eChar_add (s t : ℝ) : eChar (s + t) = eChar s * eChar t := by
  unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eChar_neg_eq_conj (t : ℝ) : eChar (-t) = starRingEnd ℂ (eChar t) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  rw [show 2 * ↑Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eChar_eq_one_iff (t : ℝ) : eChar t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) := by
  unfold eChar
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have ht : (t : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi
      simpa [mul_comm, mul_left_comm, mul_assoc] using hk
    exact ⟨k, by exact_mod_cast ht⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- Base case (`d = 1`): exact geometric-series cancellation for linear irrational phases `n ↦ α * n + β`. -/
theorem weylSum_linear_irrational {α : ℝ} (hα : Irrational α) (β : ℝ) {m : ℤ} (hm : m ≠ 0) :
    Tendsto (weylSum (fun n : ℕ => α * (n : ℝ) + β) m) atTop (nhds 0) := by
  have hζ_ne1 : eChar ((m : ℝ) * α) ≠ 1 := by
    intro h1; rw [eChar_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hq : (((k : ℚ) / (m : ℚ) : ℚ) : ℝ) = α := by
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      push_cast; field_simp [hmR]; linarith
    exact hα ⟨(k : ℚ) / (m : ℚ), hq⟩
  have hden_pos : 0 < ‖eChar ((m : ℝ) * α) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (ε * ‖eChar ((m : ℝ) * α) - 1‖))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  rw [dist_zero_right]
  unfold weylSum
  have hsum_eq : ∑ n ∈ Finset.range N, eChar ((m : ℝ) * (α * (n : ℝ) + β)) =
      eChar ((m : ℝ) * β) * ∑ n ∈ Finset.range N, (eChar ((m : ℝ) * α)) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hpow : ∀ k : ℕ, (eChar ((m : ℝ) * α)) ^ k = eChar ((m : ℝ) * (α * (k : ℝ))) := fun k => by
      induction k with
      | zero => simp [eChar]
      | succ r ihr => rw [pow_succ, ihr, ← eChar_add]; congr 1; push_cast; ring
    rw [hpow n, ← eChar_add]; congr 1; ring
  have hgeom_le : ‖∑ n ∈ Finset.range N, (eChar ((m : ℝ) * α)) ^ n‖ ≤ 2 / ‖eChar ((m : ℝ) * α) - 1‖ := by
    rw [le_div_iff₀ hden_pos, ← norm_mul, geom_sum_mul]
    calc ‖(eChar ((m : ℝ) * α)) ^ N - 1‖
        ≤ ‖(eChar ((m : ℝ) * α)) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eChar, one_pow, norm_one]; norm_num
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_eChar, one_mul]
  calc (1 / (N : ℝ)) * ‖∑ n ∈ Finset.range N, (eChar ((m : ℝ) * α)) ^ n‖
      ≤ (1 / (N : ℝ)) * (2 / ‖eChar ((m : ℝ) * α) - 1‖) :=
        mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ < ε := by
        have hN_gt : 2 / (ε * ‖eChar ((m : ℝ) * α) - 1‖) < (N : ℝ) :=
          lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
        have h1 := (div_lt_iff₀ (by positivity)).mp hN_gt
        rw [one_div_mul_eq_div, div_lt_iff₀ hN_pos, div_lt_iff₀ hden_pos]; nlinarith

/-! ## Section 2: Van der Corput's Fundamental Exponential-Sum Inequality (1931) -/

/-- **Van der Corput's Fundamental Exponential-Sum Inequality (1931)** (100% from scratch):
    For any unit-modulus sequence `z : ℕ → ℂ` (`‖z n‖ = 1`) and any `H ≥ 1`:
    `‖∑_{n < N} z n‖² ≤ ((N + H) / H) * (N + 2 ∑_{h = 1}^{H - 1} (1 - h / H) * Re (∑_{n < N - h} z (n + h) * conj (z n)))`. -/
theorem van_der_corput_inequality (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1) {N H : ℕ}
    (hH : 1 ≤ H) :
    ‖∑ n ∈ Finset.range N, z n‖ ^ 2 ≤
      (((N + H : ℕ) : ℝ) / (H : ℝ)) *
        ((N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
          (1 - (h : ℝ) / (H : ℝ)) *
            (∑ n ∈ Finset.range (N - h), z (n + h) * starRingEnd ℂ (z n)).re) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  let ind : ℕ → ℂ := fun m => if m < N then z m else 0
  let W : ℕ → ℂ := fun k => ∑ h ∈ Finset.range H, if h ≤ k then ind (k - h) else 0
  have hsum_W : ∑ k ∈ Finset.range (N + H), W k = (H : ℂ) * ∑ n ∈ Finset.range N, z n := by
    dsimp only [W]
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.range H,
        ∑ k ∈ Finset.range (N + H), (if h ≤ k then ind (k - h) else 0) = ∑ n ∈ Finset.range N, z n := by
      intro h hh
      have hhH : h < H := Finset.mem_range.mp hh
      have hsplit : ∑ k ∈ Finset.range (N + H), (if h ≤ k then ind (k - h) else 0) =
          ∑ k ∈ Finset.Ico h (N + H), ind (k - h) := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (N + H)).filter (fun k => h ≤ k) = Finset.Ico h (N + H) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hfilt]
      rw [hsplit]
      have h1 : ∑ k ∈ Finset.Ico h (N + H), ind (k - h) = ∑ m ∈ Finset.range (N + H - h), ind m :=
        Finset.sum_nbij' (fun k => k - h) (fun m => m + h)
          (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
          (fun m hm => by rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega)
          (fun k hk => by rw [Finset.mem_Ico] at hk; omega)
          (fun m _ => by omega)
          (fun k _ => rfl)
      rw [h1]
      have hsub : Finset.range N ⊆ Finset.range (N + H - h) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub (fun m _ hm => by rw [Finset.mem_range] at hm; simp [ind, hm])]
      exact Finset.sum_congr rfl fun n hn => by simp [ind, Finset.mem_range.mp hn]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, z n‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + H), ‖W k‖ ^ 2 := by
    have hlhs : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, z n‖ ^ 2 =
        ‖∑ k ∈ Finset.range (N + H), W k‖ ^ 2 := by
      rw [hsum_W, norm_mul, Complex.norm_natCast, mul_pow]
    rw [hlhs]
    have hsq1 : ‖∑ k ∈ Finset.range (N + H), W k‖ ^ 2 ≤ (∑ k ∈ Finset.range (N + H), ‖W k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hsq2 : (∑ k ∈ Finset.range (N + H), ‖W k‖) ^ 2 ≤
        ((N + H : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + H), ‖W k‖ ^ 2 := by
      simpa [Finset.card_range] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + H)) (fun _ => (1 : ℝ)) (fun k => ‖W k‖)
    exact le_trans hsq1 hsq2
  have hexpand : ∑ k ∈ Finset.range (N + H), ‖W k‖ ^ 2 =
      (H : ℝ) * (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
        ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), z (n + h) * starRingEnd ℂ (z n)).re := by
    have hnormSq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := fun w => by
      have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← h1, Complex.ofReal_re]
    simp_rw [hnormSq]
    have hinner_pair : ∀ h₁ h₂ : ℕ, h₁ < H → h₂ < H →
        ∑ k ∈ Finset.range (N + H),
          ((if h₁ ≤ k then ind (k - h₁) else 0) *
           starRingEnd ℂ (if h₂ ≤ k then ind (k - h₂) else 0)) =
        if h₁ = h₂ then ((N : ℝ) : ℂ)
        else if h₁ < h₂ then ∑ n ∈ Finset.range (N - (h₂ - h₁)), z (n + (h₂ - h₁)) * starRingEnd ℂ (z n)
        else starRingEnd ℂ (∑ n ∈ Finset.range (N - (h₁ - h₂)), z (n + (h₁ - h₂)) * starRingEnd ℂ (z n)) := by
      intro h₁ h₂ hh₁ hh₂
      have hpair_ge : ∀ a b : ℕ, a < H → b < H → a ≤ b →
          ∑ k ∈ Finset.range (N + H),
            ((if a ≤ k then ind (k - a) else 0) *
             starRingEnd ℂ (if b ≤ k then ind (k - b) else 0)) =
          ∑ n ∈ Finset.range (N - (b - a)), z (n + (b - a)) * starRingEnd ℂ (z n) := by
        intro a b ha hb hab
        have hzero_lo : ∀ k ∈ Finset.range (N + H), k ∉ Finset.Ico b (b + (N - (b - a))) →
            (if a ≤ k then ind (k - a) else 0) * starRingEnd ℂ (if b ≤ k then ind (k - b) else 0) = 0 := by
          intro k _ hk
          rw [Finset.mem_Ico] at hk
          by_cases hbk : b ≤ k
          · have hge : N ≤ k - a := by omega
            simp [ind, hge, show a ≤ k by omega]
          · simp [hbk]
        have hsub : Finset.Ico b (b + (N - (b - a))) ⊆ Finset.range (N + H) := by
          intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub hzero_lo]
        refine Finset.sum_nbij' (fun k => k - b) (fun n => n + b)
          (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
          (fun n hn => by rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega)
          (fun k hk => by rw [Finset.mem_Ico] at hk; omega)
          (fun n _ => by omega)
          (fun k hk => by
            rw [Finset.mem_Ico] at hk
            have hak : a ≤ k := by omega
            have hbk : b ≤ k := hk.1
            have hka' : k - b + (b - a) < N := by omega
            have hkb : k - b < N := by omega
            have heq : k - a = (k - b) + (b - a) := by omega
            simp only [hak, hbk, ↓reduceIte, ind, heq, hka', hkb])
      by_cases heq : h₁ = h₂
      · subst heq
        simp only [↓reduceIte]
        rw [hpair_ge h₁ h₁ hh₁ hh₁ le_rfl]
        simp only [Nat.sub_self, Nat.sub_zero, add_zero]
        have h1 : ∀ n : ℕ, z n * starRingEnd ℂ (z n) = 1 := fun n => by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz n]; norm_num
        simp [h1]
      · by_cases hlt : h₁ < h₂
        · simp only [heq, hlt, ↓reduceIte]
          exact hpair_ge h₁ h₂ hh₁ hh₂ (le_of_lt hlt)
        · have hgt : h₂ < h₁ := by omega
          simp only [heq, hlt, ↓reduceIte]
          have hconj : ∑ k ∈ Finset.range (N + H),
              ((if h₁ ≤ k then ind (k - h₁) else 0) * starRingEnd ℂ (if h₂ ≤ k then ind (k - h₂) else 0)) =
              starRingEnd ℂ (∑ k ∈ Finset.range (N + H),
                ((if h₂ ≤ k then ind (k - h₂) else 0) * starRingEnd ℂ (if h₁ ≤ k then ind (k - h₁) else 0))) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun k _ => by
              by_cases h1 : h₁ ≤ k <;> by_cases h2 : h₂ ≤ k <;> simp [h1, h2, mul_comm]
          rw [hconj, hpair_ge h₂ h₁ hh₂ hh₁ (le_of_lt hgt)]
    have hsum_C : ∑ k ∈ Finset.range (N + H), (W k * starRingEnd ℂ (W k)).re =
        (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          ∑ k ∈ Finset.range (N + H),
            ((if h₁ ≤ k then ind (k - h₁) else 0) * starRingEnd ℂ (if h₂ ≤ k then ind (k - h₂) else 0))).re := by
      have hW_exp : ∀ k, W k * starRingEnd ℂ (W k) =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (if h₁ ≤ k then ind (k - h₁) else 0) * starRingEnd ℂ (if h₂ ≤ k then ind (k - h₂) else 0) := fun k => by
        dsimp only [W]; rw [map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hswap : ∑ k ∈ Finset.range (N + H), W k * starRingEnd ℂ (W k) =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            ∑ k ∈ Finset.range (N + H),
              (if h₁ ≤ k then ind (k - h₁) else 0) * starRingEnd ℂ (if h₂ ≤ k then ind (k - h₂) else 0) := by
        simp_rw [hW_exp]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
      rw [← Complex.re_sum, hswap]
    rw [hsum_C]
    have hre_inner : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H,
        (∑ k ∈ Finset.range (N + H),
          ((if h₁ ≤ k then ind (k - h₁) else 0) * starRingEnd ℂ (if h₂ ≤ k then ind (k - h₂) else 0))).re =
        if h₁ = h₂ then (N : ℝ)
        else if h₁ < h₂ then (∑ n ∈ Finset.range (N - (h₂ - h₁)), z (n + (h₂ - h₁)) * starRingEnd ℂ (z n)).re
        else (∑ n ∈ Finset.range (N - (h₁ - h₂)), z (n + (h₁ - h₂)) * starRingEnd ℂ (z n)).re := fun h₁ hh₁ h₂ hh₂ => by
      rw [hinner_pair h₁ h₂ (Finset.mem_range.mp hh₁) (Finset.mem_range.mp hh₂)]
      split_ifs <;> simp
    have hpush : (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
        ∑ k ∈ Finset.range (N + H),
          ((if h₁ ≤ k then ind (k - h₁) else 0) * starRingEnd ℂ (if h₂ ≤ k then ind (k - h₂) else 0))).re =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          (if h₁ = h₂ then (N : ℝ)
           else if h₁ < h₂ then (∑ n ∈ Finset.range (N - (h₂ - h₁)), z (n + (h₂ - h₁)) * starRingEnd ℂ (z n)).re
           else (∑ n ∈ Finset.range (N - (h₁ - h₂)), z (n + (h₁ - h₂)) * starRingEnd ℂ (z n)).re) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun h₂ hh₂ => hre_inner h₁ hh₁ h₂ hh₂
    rw [hpush]
    let S : ℕ → ℝ := fun d => (∑ n ∈ Finset.range (N - d), z (n + d) * starRingEnd ℂ (z n)).re
    have hdiag : ∀ h₁ ∈ Finset.range H,
        (∑ h₂ ∈ Finset.range H, if h₁ = h₂ then (N : ℝ) else if h₁ < h₂ then S (h₂ - h₁) else S (h₁ - h₂)) =
        (N : ℝ) + (∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), S (h₂ - h₁)) +
          (∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₂ < h₁), S (h₁ - h₂)) := fun h₁ hh₁ => by
      have h1 : ∀ h₂, (if h₁ = h₂ then (N : ℝ) else if h₁ < h₂ then S (h₂ - h₁) else S (h₁ - h₂)) =
          (if h₁ = h₂ then (N : ℝ) else 0) + (if h₁ < h₂ then S (h₂ - h₁) else 0) +
          (if h₂ < h₁ then S (h₁ - h₂) else 0) := fun h₂ => by
        by_cases heq : h₁ = h₂
        · subst heq; simp
        · by_cases hlt : h₁ < h₂
          · have hnot : ¬ h₂ < h₁ := by omega
            simp [heq, hlt, hnot]
          · have hgt : h₂ < h₁ := by omega
            simp [heq, hlt, hgt]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_filter]
      congr 2
      rw [Finset.sum_eq_single h₁]
      · simp
      · intro h₂ _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot hh₁).elim
    rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hupper : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), S (h₂ - h₁) =
        ∑ d ∈ Finset.Ico 1 H, ((H - d : ℕ) : ℝ) * S d := by
      have hpair : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), S (h₂ - h₁) =
          ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p : ℕ × ℕ => p.1 < p.2), S (p.2 - p.1) := by
        rw [Finset.sum_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun h₁ _ => by rw [Finset.sum_filter]
      rw [hpair]
      have hmaps : ∀ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p : ℕ × ℕ => p.1 < p.2),
          p.2 - p.1 ∈ Finset.Ico 1 H := fun ⟨a, b⟩ hp => by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_Ico]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Ico] at hd
      have hfilt_eq : ((Finset.range H ×ˢ Finset.range H).filter (fun p : ℕ × ℕ => p.1 < p.2)).filter
          (fun p : ℕ × ℕ => p.2 - p.1 = d) = (Finset.range (H - d)).image (fun a => (a, a + d)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨⟨ha, hb⟩, hab⟩, hdiff⟩ => ⟨a, by omega, rfl, by omega⟩,
          fun ⟨a', ha', h1, h2⟩ => ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩
      have hconst : ∑ p ∈ ((Finset.range H ×ˢ Finset.range H).filter (fun p : ℕ × ℕ => p.1 < p.2)).filter
          (fun p : ℕ × ℕ => p.2 - p.1 = d), S (p.2 - p.1) =
          ∑ _p ∈ ((Finset.range H ×ˢ Finset.range H).filter (fun p : ℕ × ℕ => p.1 < p.2)).filter
            (fun p : ℕ × ℕ => p.2 - p.1 = d), S d :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, hfilt_eq, Finset.sum_const, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
          Finset.card_range, nsmul_eq_mul]
    have hlower : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₂ < h₁), S (h₁ - h₂) =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), S (h₂ - h₁) := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [hlower, hupper]; ring
  rw [hexpand] at hCS
  have hdiv : ‖∑ n ∈ Finset.range N, z n‖ ^ 2 ≤
      (((N + H : ℕ) : ℝ) / (H : ℝ) ^ 2) *
        ((H : ℝ) * (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
          ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), z (n + h) * starRingEnd ℂ (z n)).re) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hH_pos)]; linarith
  have hrhs_eq : (((N + H : ℕ) : ℝ) / (H : ℝ) ^ 2) *
        ((H : ℝ) * (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
          ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), z (n + h) * starRingEnd ℂ (z n)).re) =
      (((N + H : ℕ) : ℝ) / (H : ℝ)) *
        ((N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
          (1 - (h : ℝ) / (H : ℝ)) * (∑ n ∈ Finset.range (N - h), z (n + h) * starRingEnd ℂ (z n)).re) := by
    have hcoeff : ∀ h ∈ Finset.Ico 1 H,
        ((H - h : ℕ) : ℝ) / (H : ℝ) = 1 - (h : ℝ) / (H : ℝ) := fun h hh => by
      have hle : h ≤ H := le_of_lt (Finset.mem_Ico.mp hh).2
      rw [Nat.cast_sub hle]; field_simp [ne_of_gt hH_pos]
    have hsum_div : (∑ h ∈ Finset.Ico 1 H,
        ((H - h : ℕ) : ℝ) * (∑ n ∈ Finset.range (N - h), z (n + h) * starRingEnd ℂ (z n)).re) / (H : ℝ) =
        ∑ h ∈ Finset.Ico 1 H,
          (1 - (h : ℝ) / (H : ℝ)) * (∑ n ∈ Finset.range (N - h), z (n + h) * starRingEnd ℂ (z n)).re := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun h hh => by rw [mul_div_right_comm, hcoeff h hh]
    rw [← hsum_div]; field_simp [ne_of_gt hH_pos]
  rwa [hrhs_eq] at hdiv

/-! ## Section 3: Van der Corput Difference Theorem for Weyl Exponential Sums (1931) -/

/-- **Van der Corput's Difference Theorem for Weyl Sums (1931)** (100% from scratch):
    If for every integer shift `h ≥ 1`, the Weyl exponential average of the differenced sequence
    `n ↦ x (n + h) - x n` at frequency `m` converges to `0`, then the Weyl exponential average
    of `x` at frequency `m` converges to `0`. -/
theorem van_der_corput_weyl_sums {x : ℕ → ℝ} {m : ℤ}
    (hdiff : ∀ h : ℕ, 1 ≤ h → Tendsto (weylSum (fun n => x (n + h) - x n) m) atTop (nhds 0)) :
    Tendsto (weylSum x m) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H, hH_gt⟩ := exists_nat_gt (4 / ε ^ 2)
  have hH_pos : 1 ≤ H := by
    by_contra h0; push Not at h0
    have hH0 : H = 0 := by omega
    subst hH0; simp at hH_gt
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hε)]
  have hH_real : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
  have hshift_tend : ∀ h ∈ Finset.Ico 1 H,
      Tendsto (fun N : ℕ =>
        (1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h),
          eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re)
        atTop (nhds 0) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
    have hre : Tendsto (fun N : ℕ => (weylSum (fun n => x (n + h) - x n) m N).re) atTop (nhds 0) := by
      simpa only [Function.comp_def, Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp (hdiff h hh1)
    rw [Metric.tendsto_atTop] at hre ⊢
    intro η hη
    obtain ⟨N₁, hN₁⟩ := hre (η / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (h : ℝ) / η)
    refine ⟨max (max N₁ N₂) (h + 1), fun N hN => ?_⟩
    have hN_gt_h : h < N := lt_of_lt_of_le (Nat.lt_succ_self h) (le_trans (le_max_right _ _) hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ n : ℕ, eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n)) =
        eChar ((m : ℝ) * (x (n + h) - x n)) := fun n => by
      rw [← eChar_neg_eq_conj, ← eChar_add]; congr 1; ring
    simp_rw [hterm]
    have htail : (∑ n ∈ Finset.range N, eChar ((m : ℝ) * (x (n + h) - x n))) -
        (∑ n ∈ Finset.range (N - h), eChar ((m : ℝ) * (x (n + h) - x n))) =
        ∑ n ∈ Finset.Ico (N - h) N, eChar ((m : ℝ) * (x (n + h) - x n)) :=
      (eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico
        (fun n => eChar ((m : ℝ) * (x (n + h) - x n))) (by omega : N - h ≤ N))).symm
    have hdiff_le : |(weylSum (fun n => x (n + h) - x n) m N).re -
        (1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h), eChar ((m : ℝ) * (x (n + h) - x n))).re| ≤
        (h : ℝ) / (N : ℝ) := by
      unfold weylSum
      rw [Complex.re_ofReal_mul, ← mul_sub, ← Complex.sub_re, htail,
          abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ))]
      calc (1 / (N : ℝ)) * |(∑ n ∈ Finset.Ico (N - h) N, eChar ((m : ℝ) * (x (n + h) - x n))).re|
          ≤ (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ico (N - h) N, eChar ((m : ℝ) * (x (n + h) - x n))‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
        _ ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico (N - h) N, ‖eChar ((m : ℝ) * (x (n + h) - x n))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (h : ℝ) / (N : ℝ) := by
            simp only [norm_eChar, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            rw [show N - (N - h) = h by omega]; ring
    have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    rw [Real.dist_eq, sub_zero] at h1 ⊢
    have h2 : (h : ℝ) / (N : ℝ) < η / 2 := by
      have hN_big : 2 * (h : ℝ) / η < (N : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
      have h3 := (div_lt_iff₀ hη).mp hN_big
      rw [div_lt_iff₀ hN_pos]; linarith
    have htri := abs_sub_le ((1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h), eChar ((m : ℝ) * (x (n + h) - x n))).re)
      (weylSum (fun n => x (n + h) - x n) m N).re 0
    simp only [sub_zero] at htri
    rw [abs_sub_comm] at htri
    linarith
  have hsum_tend : Tendsto (fun N : ℕ =>
      2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) *
        ((1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h),
          eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re))
      atTop (nhds 0) := by
    have hsum_aux : ∀ (s : Finset ℕ) (g : ℕ → ℕ → ℝ),
        (∀ i ∈ s, Tendsto (g i) atTop (nhds 0)) →
        Tendsto (fun N => ∑ i ∈ s, g i N) atTop (nhds 0) := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat iht =>
        have heq : (fun N => ∑ i ∈ insert a t, g i N) = fun N => g a N + ∑ i ∈ t, g i N :=
          funext fun N => Finset.sum_insert hat
        rw [heq, show (0 : ℝ) = 0 + 0 by ring]
        exact (hg a (Finset.mem_insert_self _ _)).add (iht fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h1 := hsum_aux (Finset.Ico 1 H)
      (fun h N => (1 - (h : ℝ) / (H : ℝ)) *
        ((1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h),
          eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re))
      (fun h hh => by simpa using (hshift_tend h hh).const_mul (1 - (h : ℝ) / (H : ℝ)))
    simpa using h1.const_mul 2
  rw [Metric.tendsto_atTop] at hsum_tend
  obtain ⟨N₁, hN₁⟩ := hsum_tend (ε ^ 2 / 4) (by positivity)
  refine ⟨max (max N₁ (2 * H)) 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  have hN_ge_2H : (2 * H : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hvdc := van_der_corput_inequality (fun n => eChar ((m : ℝ) * x n))
    (fun n => norm_eChar _) hH_pos (N := N)
  have hsq_le : ‖weylSum x m N‖ ^ 2 < ε ^ 2 := by
    unfold weylSum
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hdiv_vdc : (1 / (N : ℝ)) ^ 2 * ‖∑ n ∈ Finset.range N, eChar ((m : ℝ) * x n)‖ ^ 2 ≤
        (((N + H : ℕ) : ℝ) / (N : ℝ)) *
          (1 / (H : ℝ) + (1 / (H : ℝ)) * (2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) *
            ((1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h),
              eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re))) := by
      have hmul := mul_le_mul_of_nonneg_left hvdc (by positivity : 0 ≤ (1 / (N : ℝ)) ^ 2)
      have hrhs_eq : (1 / (N : ℝ)) ^ 2 * ((((N + H : ℕ) : ℝ) / (H : ℝ)) *
            ((N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) *
              (∑ n ∈ Finset.range (N - h),
                eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re)) =
          (((N + H : ℕ) : ℝ) / (N : ℝ)) *
            (1 / (H : ℝ) + (1 / (H : ℝ)) * (2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) *
              ((1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h),
                eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re))) := by
        have hpull : (∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) *
            ((1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h),
              eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re)) =
            (1 / (N : ℝ)) * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) *
              (∑ n ∈ Finset.range (N - h),
                eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
        rw [hpull]; field_simp [ne_of_gt hN_pos, ne_of_gt hH_real]
      rwa [hrhs_eq] at hmul
    have hfac_le : (((N + H : ℕ) : ℝ) / (N : ℝ)) ≤ 3 / 2 := by
      rw [div_le_iff₀ hN_pos]; push_cast; linarith
    have hinvH : 1 / (H : ℝ) < ε ^ 2 / 4 := by
      rw [div_lt_iff₀ hH_real]; linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hH_gt]
    have htail_lt := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    rw [Real.dist_eq, sub_zero] at htail_lt
    have htail_le : (1 / (H : ℝ)) * (2 * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / (H : ℝ)) *
        ((1 / (N : ℝ)) * (∑ n ∈ Finset.range (N - h),
          eChar ((m : ℝ) * x (n + h)) * starRingEnd ℂ (eChar ((m : ℝ) * x n))).re)) ≤ ε ^ 2 / 4 := by
      have h1 : (1 / (H : ℝ)) ≤ 1 := (div_le_one hH_real).mpr (by exact_mod_cast hH_pos)
      have h2 := le_of_lt (abs_lt.mp htail_lt).2
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hH_real, sq_pos_of_pos hε]
    calc (1 / (N : ℝ)) ^ 2 * ‖∑ n ∈ Finset.range N, eChar ((m : ℝ) * x n)‖ ^ 2
        ≤ (((N + H : ℕ) : ℝ) / (N : ℝ)) * (ε ^ 2 / 2) :=
          le_trans hdiv_vdc (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ ≤ (3 / 2) * (ε ^ 2 / 2) := mul_le_mul_of_nonneg_right hfac_le (by positivity)
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  rw [dist_zero_right]
  nlinarith [norm_nonneg (weylSum x m N), sq_nonneg (‖weylSum x m N‖ - ε)]

/-- Full Weyl-criterion form of Van der Corput's Difference Theorem (1931):
    if every positive shift difference satisfies Weyl's criterion, so does `x`. -/
theorem van_der_corput_weyl_all {x : ℕ → ℝ}
    (hdiff : ∀ h : ℕ, 1 ≤ h → ∀ m : ℤ, m ≠ 0 → Tendsto (weylSum (fun n => x (n + h) - x n) m) atTop (nhds 0)) :
    ∀ m : ℤ, m ≠ 0 → Tendsto (weylSum x m) atTop (nhds 0) :=
  fun m hm => van_der_corput_weyl_sums fun h hh => hdiff h hh m hm

/-! ## Section 4: Polynomial Forward Differences & Weyl's Arbitrary-Degree Theorem (1916) -/

/-- Discrete forward difference operator `Δ_h P (X) = P (X + h) - P (X)` on `ℝ[X]`. -/
noncomputable def polyDiff (h : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.X + Polynomial.C (h : ℝ)) - P

lemma polyDiff_eval (h : ℕ) (P : Polynomial ℝ) (n : ℕ) :
    (polyDiff h P).eval (n : ℝ) = P.eval ((n + h : ℕ) : ℝ) - P.eval (n : ℝ) := by
  unfold polyDiff
  simp [Polynomial.eval_comp]

private lemma coeff_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Polynomial.coeff_add, ih, Finset.sum_insert hat]

private lemma coeff_X_add_C_pow (c : ℝ) (j k : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ j).coeff k =
      if k ≤ j then (Nat.choose j k : ℝ) * c ^ (j - k) else 0 := by
  rw [add_pow, coeff_finset_sum']
  have hterm : ∀ m : ℕ, (Polynomial.X ^ m * Polynomial.C c ^ (j - m) * (Nat.choose j m : Polynomial ℝ)).coeff k =
      if m = k then (Nat.choose j k : ℝ) * c ^ (j - k) else 0 := fun m => by
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp [mul_comm]
    · simp [hmk, Ne.symm hmk]
  simp_rw [hterm]
  by_cases hkj : k ≤ j
  · simp only [hkj, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj))).elim
  · simp only [hkj, ↓reduceIte]
    exact Finset.sum_eq_zero fun m hm => by
      have hmk : m ≠ k := by rw [Finset.mem_range] at hm; omega
      simp [hmk]

private lemma coeff_polyDiff (h : ℕ) (P : Polynomial ℝ) (k : ℕ) :
    (polyDiff h P).coeff k =
      (∑ j ∈ Finset.range (P.natDegree + 1),
        if k ≤ j then P.coeff j * ((Nat.choose j k : ℝ) * (h : ℝ) ^ (j - k)) else 0) - P.coeff k := by
  unfold polyDiff
  rw [Polynomial.coeff_sub]
  congr 1
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [Polynomial.sum_comp, coeff_finset_sum']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul,
      coeff_X_add_C_pow]
  split_ifs <;> ring

/-- Exact degree drop of `Δ_h P`: for any `P ∈ ℝ[X]` with `P.natDegree ≥ 2` and `h ≥ 1`,
    `(polyDiff h P).natDegree = P.natDegree - 1` and
    `(polyDiff h P).leadingCoeff = P.natDegree * h * P.leadingCoeff`. -/
theorem polyDiff_natDegree_and_leadingCoeff {P : Polynomial ℝ} (hd : 2 ≤ P.natDegree)
    {h : ℕ} (hh : 1 ≤ h) :
    (polyDiff h P).natDegree = P.natDegree - 1 ∧
    (polyDiff h P).leadingCoeff = (P.natDegree : ℝ) * (h : ℝ) * P.leadingCoeff := by
  have hPne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega
  set d := P.natDegree
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  -- For every `k ≥ d`, `(polyDiff h P).coeff k = 0`!
  have hcoeff_ge : ∀ k, d ≤ k → (polyDiff h P).coeff k = 0 := by
    intro k hk
    rw [coeff_polyDiff]
    by_cases hkd : k = d
    · subst hkd
      have hsum : ∑ j ∈ Finset.range (d + 1),
          (if d ≤ j then P.coeff j * ((Nat.choose j d : ℝ) * (h : ℝ) ^ (j - d)) else 0) = P.coeff d := by
        rw [Finset.sum_eq_single d]
        · simp
        · intro j hj hjd
          rw [Finset.mem_range] at hj
          have hnot : ¬ d ≤ j := by omega
          simp [hnot]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
      rw [hsum, sub_self]
    · have hgt : d < k := lt_of_le_of_ne hk (Ne.symm hkd)
      have hsum : ∑ j ∈ Finset.range (d + 1),
          (if k ≤ j then P.coeff j * ((Nat.choose j k : ℝ) * (h : ℝ) ^ (j - k)) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_range] at hj
          have hnot : ¬ k ≤ j := by omega
          simp [hnot]
      rw [hsum, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, sub_self]
  -- At `k = d - 1`, `(polyDiff h P).coeff (d - 1) = d * h * P.leadingCoeff ≠ 0`!
  have hcoeff_top : (polyDiff h P).coeff (d - 1) = (d : ℝ) * (h : ℝ) * P.leadingCoeff := by
    rw [coeff_polyDiff]
    have hsplit : Finset.range (d + 1) = insert d (insert (d - 1) (Finset.range (d - 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    have hd_not : d ∉ insert (d - 1) (Finset.range (d - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_range]; omega
    have hd1_not : d - 1 ∉ Finset.range (d - 1) := by simp
    have hlow : ∑ j ∈ Finset.range (d - 1),
        (if d - 1 ≤ j then P.coeff j * ((Nat.choose j (d - 1) : ℝ) * (h : ℝ) ^ (j - (d - 1))) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [Finset.mem_range] at hj
        have hnot : ¬ d - 1 ≤ j := by omega
        simp [hnot]
    rw [hsplit, Finset.sum_insert hd_not, Finset.sum_insert hd1_not, hlow, add_zero]
    have h1 : d - 1 ≤ d := by omega
    have hsub1 : d - (d - 1) = 1 := by omega
    have hch : Nat.choose d (d - 1) = d := by
      rw [← Nat.choose_symm h1, hsub1, Nat.choose_one_right]
    simp only [h1, le_rfl, ↓reduceIte, hsub1, Nat.sub_self, Nat.choose_self, pow_zero, pow_one,
      Nat.cast_one, mul_one, hch]
    rw [show P.coeff d = P.leadingCoeff from rfl]
    ring
  have hcoeff_top_ne : (polyDiff h P).coeff (d - 1) ≠ 0 := by
    rw [hcoeff_top]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hd_pos) (ne_of_gt hh_pos)) hlc_ne
  have hdeg : (polyDiff h P).natDegree = d - 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact hcoeff_ge k (by omega)
    · exact Polynomial.le_natDegree_of_ne_zero hcoeff_top_ne
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_top]

private lemma irrational_nat_mul {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : Irrational α) :
    Irrational ((k : ℝ) * α) := by
  rintro ⟨q, hq⟩
  refine hα ⟨q / (k : ℚ), ?_⟩
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hkR]; linarith

/-- **Weyl's Arbitrary-Degree Polynomial Exponential-Sum Theorem (1916)** (100% from scratch):
    For EVERY polynomial `P ∈ ℝ[X]` of ANY degree `d ≥ 1` whose leading coefficient is irrational,
    and every nonzero integer `m ≠ 0`, the Weyl exponential average
    `(1 / N) ∑_{n < N} exp(2π i m P(n))` converges to `0` as `N → ∞`. -/
theorem weyl_polynomial_exp_sum_tendsto :
    ∀ (d : ℕ) (P : Polynomial ℝ), P.natDegree = d → 1 ≤ d → Irrational P.leadingCoeff →
      ∀ m : ℤ, m ≠ 0 → Tendsto (weylSum (fun n : ℕ => P.eval (n : ℝ)) m) atTop (nhds 0) := by
  intro d
  induction d with
  | zero => intro _ _ hd; omega
  | succ k ih =>
    intro P hdeg _ hirr m hm
    cases k with
    | zero =>
      -- Base case `deg P = 1`: `P(x) = a * x + b` with irrational `a = P.leadingCoeff`!
      have hP_lin : ∀ n : ℕ, P.eval (n : ℝ) = P.leadingCoeff * (n : ℝ) + P.coeff 0 := fun n => by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, hdeg]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [Polynomial.leadingCoeff, hdeg]; ring
      have heq : (fun n : ℕ => P.eval (n : ℝ)) = fun n : ℕ => P.leadingCoeff * (n : ℝ) + P.coeff 0 :=
        funext hP_lin
      rw [heq]
      exact weylSum_linear_irrational hirr (P.coeff 0) hm
    | succ r =>
      -- Inductive step `deg P = r + 2 ≥ 2`: apply Van der Corput / Weyl differencing!
      apply van_der_corput_weyl_sums
      intro h hh
      have hd2 : 2 ≤ P.natDegree := by omega
      obtain ⟨hdeg_diff, hlc_diff⟩ := polyDiff_natDegree_and_leadingCoeff hd2 hh
      have hdeg_eq : (polyDiff h P).natDegree = r + 1 := by omega
      have hirr_diff : Irrational (polyDiff h P).leadingCoeff := by
        rw [hlc_diff, mul_assoc]
        have hdh : 1 ≤ P.natDegree * h := Nat.mul_pos (by omega) hh
        have hcast : ((P.natDegree * h : ℕ) : ℝ) * P.leadingCoeff =
            (P.natDegree : ℝ) * ((h : ℝ) * P.leadingCoeff) := by push_cast; ring
        rw [← hcast]
        exact irrational_nat_mul hdh hirr
      have heval : (fun n : ℕ => P.eval ((n + h : ℕ) : ℝ) - P.eval (n : ℝ)) =
          fun n : ℕ => (polyDiff h P).eval (n : ℝ) :=
        funext fun n => (polyDiff_eval h P n).symm
      rw [heval]
      exact ih (polyDiff h P) hdeg_eq (by omega) hirr_diff m hm

/-- **Weyl's Monomial Exponential-Sum Theorem (1916)**:
    For every degree `d ≥ 1`, irrational `α`, and `m ≠ 0`,
    `(1 / N) ∑_{n < N} exp(2π i m α n^d) → 0`. -/
theorem weyl_monomial_exp_sum_tendsto {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : Irrational α)
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto (weylSum (fun n : ℕ => α * (n : ℝ) ^ d) m) atTop (nhds 0) := by
  let P : Polynomial ℝ := Polynomial.C α * Polynomial.X ^ d
  have hα0 : α ≠ 0 := hα.ne_zero
  have hdeg : P.natDegree = d := by
    dsimp only [P]
    rw [Polynomial.natDegree_C_mul_X_pow d α hα0]
  have hlc : P.leadingCoeff = α := by
    dsimp only [P]
    rw [Polynomial.leadingCoeff_C_mul_X_pow]
  have heval : (fun n : ℕ => α * (n : ℝ) ^ d) = fun n : ℕ => P.eval (n : ℝ) := by
    funext n; simp [P]
  rw [heval]
  exact weyl_polynomial_exp_sum_tendsto d P hdeg hd (by rwa [hlc]) m hm

/-- **Weyl's Quadratic Exponential-Sum Theorem (1916)**:
    For every irrational `α`, arbitrary `β, γ ∈ ℝ`, and `m ≠ 0`,
    `(1 / N) ∑_{n < N} exp(2π i m (α n² + β n + γ)) → 0`. -/
theorem weyl_quadratic_exp_sum_tendsto {α : ℝ} (hα : Irrational α) (β γ : ℝ)
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto (weylSum (fun n : ℕ => α * (n : ℝ) ^ 2 + β * (n : ℝ) + γ) m) atTop (nhds 0) := by
  let P : Polynomial ℝ := Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ
  have hα0 : α ≠ 0 := hα.ne_zero
  have hdeg_lin : (Polynomial.C β * Polynomial.X + Polynomial.C γ).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  have hdeg_q : (Polynomial.C α * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 α hα0
  have hP_eq : P = Polynomial.C α * Polynomial.X ^ 2 + (Polynomial.C β * Polynomial.X + Polynomial.C γ) := by
    dsimp only [P]; ring
  have hdeg : P.natDegree = 2 := by
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hdeg_q
  have hlc : P.leadingCoeff = α := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp [P]
  have heval : (fun n : ℕ => α * (n : ℝ) ^ 2 + β * (n : ℝ) + γ) = fun n : ℕ => P.eval (n : ℝ) := by
    funext n; simp [P]
  rw [heval]
  exact weyl_polynomial_exp_sum_tendsto 2 P hdeg (by omega) (by rwa [hlc]) m hm

end VanDerCorputWeylDifferencing
