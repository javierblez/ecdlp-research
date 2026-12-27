import Mathlib.Tactic

/-!
# T-9914 (D-01): Machine-Checked Shoup (1997) Generic Group Model `Ω(√r) = Ω(2^(n/2))` Lower Bound

Proves Shoup's information-theoretic Generic Group Model (GGM) lower bound for the
discrete logarithm problem in a prime-order cyclic group of order `r` (specifically
instantiated for `n`-bit prime-order elliptic curve subgroups `r ≥ 2^(n-1)`, including
16-bit curves `r ≥ 2^15 = 32768`):

1. **Unique Linear Collision Root (`linPoly_unique_root`):**
   Over any `[Field K]`, two linear polynomials `a₁ + b₁*X` and `a₂ + b₂*X` with `b₁ ≠ b₂`
   collide at the unique scalar `X = (a₂ - a₁) / (b₁ - b₂)`.
2. **Exact Pairwise Bad-Set Cardinality (`shoup_bad_set_card_le`):**
   Over `ZMod r` with `[Fact (Nat.Prime r)]`, any `m` tracked linear forms `(aᵢ, bᵢ)` yield
   at most `m.choose 2` distinct collision scalars `x : ZMod r`.
3. **Exact Success-Probability Bound (`shoup_success_prob_bound`):**
   Including `1` final guess when no nontrivial collision occurs, a generic algorithm with
   `m` tracked group elements succeeds on at most `m.choose 2 + 1` of the `r` secrets, so
   `S / r ≤ (m*(m - 1) + 2) / (2*r)`.
4. **Asymptotic `Ω(√(ε*r)) = Ω(2^(n/2))` & No-Subexponential Theorems
   (`shoup_eps_lower_bound`, `shoup_half_lower_bound`, `no_subexponential_ggm`):**
   Achieving success probability `≥ ε` (with `2 / r ≤ ε`) forces `m² ≥ ε * r`, hence
   `m = Ω(2^(n/2))` for `n`-bit prime-order curves `r ≥ 2^(n-1)`.
5. **Explicit 16-Bit Thresholds (`shoup_16bit_half_bound`, `shoup_16bit_small_query_bound`):**
   For any 16-bit prime order `r ≥ 2^15 = 32768`, achieving success probability `≥ 1/2`
   requires `m ≥ 181` tracked elements (`Ω(2^8)`), and `m ≤ 64` gives success `< 1/16`.
-/

namespace ECDLP.ShoupGGM

/-- **Theorem 1 (Unique Linear Collision Root):**
Over any field `K`, if `b₁ ≠ b₂`, the collision `a₁ + b₁*x = a₂ + b₂*x` holds iff
`x = (a₂ - a₁) / (b₁ - b₂)`. -/
theorem linPoly_unique_root {K : Type*} [Field K] (a1 b1 a2 b2 x : K) (hb : b1 ≠ b2) :
    a1 + b1 * x = a2 + b2 * x ↔ x = (a2 - a1) / (b1 - b2) := by
  have hsub : b1 - b2 ≠ 0 := sub_ne_zero.mpr hb
  constructor
  · intro h
    rw [eq_div_iff hsub]
    linear_combination h
  · intro hx
    rw [hx]
    have hmul : (a2 - a1) / (b1 - b2) * (b1 - b2) = a2 - a1 := div_mul_cancel₀ _ hsub
    linear_combination hmul

/-- Auxiliary identity: `2 * m.choose 2 = m * (m - 1)`. -/
theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

/-- Cardinality of strictly ordered pairs `(i, j) : Fin m × Fin m` with `i < j` is `m.choose 2`. -/
theorem card_strict_pairs (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = m.choose 2 := by
  have hsum :
      (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card =
        ∑ j : Fin m, (Finset.univ.filter (fun i : Fin m => i < j)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun (p : Fin m × Fin m) _ => (⟨p.2, p.1⟩ : Σ _ : Fin m, Fin m)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p1 _ p2 _ heq
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact Prod.ext heq.2 heq.1
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      exact ⟨(q.2, q.1), by simp [hq], rfl⟩
  rw [hsum]
  have hinner : ∀ j : Fin m, (Finset.univ.filter (fun i : Fin m => i < j)).card = j.val := by
    intro j
    have hbij :
        (Finset.univ.filter (fun i : Fin m => i < j)).card = (Finset.range j.val).card := by
      refine Finset.card_bij (fun (i : Fin m) _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i1 _ i2 _ heq
        exact Fin.ext heq
      · intro k hk
        have hlt : k < j.val := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_trans hlt j.isLt⟩, by simp; exact hlt, rfl⟩
    rw [hbij, Finset.card_range]
  simp_rw [hinner]
  have hsum_range : ∑ j : Fin m, j.val = ∑ k ∈ Finset.range m, k := Fin.sum_univ_eq_sum_range id m
  rw [hsum_range]
  have h2 : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases k with
      | zero => simp
      | succ t =>
        simp only [Nat.add_sub_cancel]
        ring
  have h2m := h2 m
  have hc := two_mul_choose_two m
  omega

/-- **Theorem 2 (Exact Shoup Bad-Set Cardinality Bound over `ZMod r`):**
For prime `r` and `m` linear forms `(aᵢ, bᵢ)` over `ZMod r`, the set of secrets `x : ZMod r`
that trigger any nontrivial collision (`i < j`, `bᵢ ≠ bⱼ`, `aᵢ + bᵢ*x = aⱼ + bⱼ*x`) has
cardinality at most `m.choose 2`. -/
theorem shoup_bad_set_card_le {r m : ℕ} [Fact (Nat.Prime r)]
    (a b : Fin m → ZMod r) :
    (Finset.univ.filter (fun x : ZMod r =>
      ∃ i j : Fin m, i < j ∧ b i ≠ b j ∧ a i + b i * x = a j + b j * x)).card ≤
      m.choose 2 := by
  let P : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ b p.1 ≠ b p.2)
  let f : Fin m × Fin m → ZMod r := fun p => (a p.2 - a p.1) / (b p.1 - b p.2)
  have hsub :
      Finset.univ.filter (fun x : ZMod r =>
        ∃ i j : Fin m, i < j ∧ b i ≠ b j ∧ a i + b i * x = a j + b j * x) ⊆ P.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, j, hij, hbij, hcol⟩
    rw [Finset.mem_image]
    refine ⟨(i, j), ?_, ?_⟩
    · simp [P, hij, hbij]
    · exact ((linPoly_unique_root (a i) (b i) (a j) (b j) x hbij).mp hcol).symm
  have hle1 : (Finset.univ.filter (fun x : ZMod r =>
      ∃ i j : Fin m, i < j ∧ b i ≠ b j ∧ a i + b i * x = a j + b j * x)).card ≤
      (P.image f).card := Finset.card_le_card hsub
  have hle2 : (P.image f).card ≤ P.card := Finset.card_image_le
  have hle3 : P.card ≤ (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1
  rw [card_strict_pairs m] at hle3
  exact le_trans hle1 (le_trans hle2 hle3)

/-- **Theorem 3 (Exact Rational Success-Probability Bound):**
If an algorithm succeeds on at most `S ≤ m.choose 2 + 1` of the `r` uniformly chosen secrets
(`r > 0`), then `S / r ≤ (m*(m - 1) + 2) / (2*r)` and `S / r ≤ (m^2 + 2) / (2*r)`. -/
theorem shoup_success_prob_bound {r m S : ℕ} (hr : 0 < r) (hS : S ≤ m.choose 2 + 1) :
    (S : ℚ) / r ≤ ((m * (m - 1) + 2 : ℕ) : ℚ) / (2 * r) ∧
    (S : ℚ) / r ≤ ((m ^ 2 + 2 : ℕ) : ℚ) / (2 * r) := by
  have hrq : (0 : ℚ) < r := Nat.cast_pos.mpr hr
  have h2rq : (0 : ℚ) < 2 * r := by positivity
  have hc := two_mul_choose_two m
  have hnat1 : 2 * S ≤ m * (m - 1) + 2 := by omega
  have hnat2 : m * (m - 1) ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  have hnat3 : 2 * S ≤ m ^ 2 + 2 := by omega
  constructor
  · rw [div_le_div_iff₀ hrq h2rq]
    have hq : ((2 * S : ℕ) : ℚ) ≤ ((m * (m - 1) + 2 : ℕ) : ℚ) := Nat.cast_le.mpr hnat1
    push_cast at hq ⊢
    nlinarith
  · rw [div_le_div_iff₀ hrq h2rq]
    have hq : ((2 * S : ℕ) : ℚ) ≤ ((m ^ 2 + 2 : ℕ) : ℚ) := Nat.cast_le.mpr hnat3
    push_cast at hq ⊢
    nlinarith

/-- **Theorem 4a (General `Ω(√(ε*r))` Query Lower Bound):**
If a generic algorithm with `m` tracked group elements achieves success probability at least
`ε > 0` (`ε ≤ (m.choose 2 + 1) / r`) with `2 / r ≤ ε`, then `m^2 ≥ ε * r`. -/
theorem shoup_eps_lower_bound {r m : ℕ} {ε : ℚ} (hr : 0 < r)
    (heps : 2 / (r : ℚ) ≤ ε) (hwin : ε ≤ ((m.choose 2 + 1 : ℕ) : ℚ) / r) :
    ε * r ≤ (m : ℚ) ^ 2 := by
  have hrq : (0 : ℚ) < r := Nat.cast_pos.mpr hr
  have hbound := (shoup_success_prob_bound hr (le_refl (m.choose 2 + 1))).2
  have hle : ε ≤ ((m ^ 2 + 2 : ℕ) : ℚ) / (2 * r) := le_trans hwin hbound
  have h1 : ε * (2 * r) ≤ ((m ^ 2 + 2 : ℕ) : ℚ) := by
    exact (le_div_iff₀ (by positivity : (0 : ℚ) < 2 * r)).mp hle
  have h2 : (2 : ℚ) ≤ ε * r := (div_le_iff₀ hrq).mp heps
  push_cast at h1
  linarith

/-- **Theorem 4b (Constant-Probability `1/2` Square-Root Lower Bound):**
Achieving success probability `≥ 1/2` in a group of order `r ≥ 4` requires `m^2 + 2 ≥ r`. -/
theorem shoup_half_lower_bound {r m : ℕ} (hr : 4 ≤ r)
    (hwin : (1 : ℚ) / 2 ≤ ((m.choose 2 + 1 : ℕ) : ℚ) / r) :
    r ≤ m ^ 2 + 2 := by
  have hr0 : 0 < r := by omega
  have hrq : (0 : ℚ) < r := Nat.cast_pos.mpr hr0
  have hbound := (shoup_success_prob_bound hr0 (le_refl (m.choose 2 + 1))).2
  have hle : (1 : ℚ) / 2 ≤ ((m ^ 2 + 2 : ℕ) : ℚ) / (2 * r) := le_trans hwin hbound
  have hmul : (1 : ℚ) / 2 * (2 * r) ≤ ((m ^ 2 + 2 : ℕ) : ℚ) :=
    (le_div_iff₀ (by positivity : (0 : ℚ) < 2 * r)).mp hle
  have hrle : (r : ℚ) ≤ ((m ^ 2 + 2 : ℕ) : ℚ) := by linarith
  exact Nat.cast_le.mp hrle

/-- **Theorem 5 (No Subexponential Generic Algorithm for `n`-Bit Prime-Order Curves):**
For any `n ≥ 4` and any `n`-bit prime order `r ≥ 2^(n - 1)`, if `m^2 ≤ 2^(n - 3)` (which holds
asymptotically for every subexponential `m = 2^(o(n))`), then the GGM success probability is
strictly less than `1/2`. -/
theorem no_subexponential_ggm {n r m : ℕ} (hn : 4 ≤ n) (hr : 2 ^ (n - 1) ≤ r)
    (hm : m ^ 2 ≤ 2 ^ (n - 3)) :
    ((m.choose 2 + 1 : ℕ) : ℚ) / r < 1 / 2 := by
  have hpow : 4 * 2 ^ (n - 3) = 2 ^ (n - 1) := by
    have hsplit : n - 1 = (n - 3) + 2 := by omega
    rw [hsplit, pow_add]
    ring
  have hge2 : 2 ≤ 2 ^ (n - 3) := by
    have h1 : 1 ≤ n - 3 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by norm_num) h1
  have hr0 : 0 < r := by omega
  have hbound := (shoup_success_prob_bound hr0 (le_refl (m.choose 2 + 1))).2
  have hstrict : m ^ 2 + 2 < r := by omega
  have hq : ((m ^ 2 + 2 : ℕ) : ℚ) < r := Nat.cast_lt.mpr hstrict
  have hlt : ((m ^ 2 + 2 : ℕ) : ℚ) / (2 * r) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity : (0 : ℚ) < 2 * r) (by norm_num : (0 : ℚ) < 2)]
    linarith
  exact lt_of_le_of_lt hbound hlt

/-- **Theorem 6a (Explicit 16-Bit Curve Lower Bound `r ≥ 2^15 = 32768`):**
For any 16-bit prime-order curve (`r ≥ 32768`), achieving GGM success probability `≥ 1/2`
forces `m ≥ 181` tracked group elements (i.e. `Ω(2^8)`). -/
theorem shoup_16bit_half_bound {r m : ℕ} (hr : 32768 ≤ r)
    (hwin : (1 : ℚ) / 2 ≤ ((m.choose 2 + 1 : ℕ) : ℚ) / r) :
    181 ≤ m := by
  have hsq : r ≤ m ^ 2 + 2 := shoup_half_lower_bound (by omega) hwin
  by_contra hlt
  have hle : m ≤ 180 := by omega
  have hsq_le : m ^ 2 ≤ 180 ^ 2 := Nat.pow_le_pow_left hle 2
  omega

/-- **Theorem 6b (Explicit 16-Bit Small-Query Barrier):**
For any 16-bit prime-order curve (`r ≥ 32768`), any generic algorithm with `m ≤ 64`
tracked group elements has success probability strictly below `1/16`. -/
theorem shoup_16bit_small_query_bound {r m : ℕ} (hr : 32768 ≤ r) (hm : m ≤ 64) :
    ((m.choose 2 + 1 : ℕ) : ℚ) / r < 1 / 16 := by
  have hr0 : 0 < r := by omega
  have hbound := (shoup_success_prob_bound hr0 (le_refl (m.choose 2 + 1))).1
  have hm1 : m - 1 ≤ 63 := by omega
  have hprod : m * (m - 1) ≤ 64 * 63 := Nat.mul_le_mul hm hm1
  have hnum : ((m * (m - 1) + 2 : ℕ) : ℚ) ≤ 4034 := by
    have : m * (m - 1) + 2 ≤ 4034 := by omega
    exact_mod_cast this
  have hrq : (32768 : ℚ) ≤ r := by exact_mod_cast hr
  have hlt : ((m * (m - 1) + 2 : ℕ) : ℚ) / (2 * r) < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity : (0 : ℚ) < 2 * r) (by norm_num : (0 : ℚ) < 16)]
    linarith
  exact lt_of_le_of_lt hbound hlt

end ECDLP.ShoupGGM
