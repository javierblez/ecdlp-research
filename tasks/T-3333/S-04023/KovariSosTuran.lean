import Mathlib

/-!
# The Kővári–Sós–Turán Theorem (1954), Zarankiewicz Problem, Reiman's `C₄`-Free Bound (1958), & Point-Line Incidences

A 100%-from-scratch Lean 4 + Mathlib formalization of extremal bipartite and forbidden-subgraph theory:

1. **Exact Discrete Convexity of Binomial Sums** (`choose_step_le`, `sum_choose_falling_bound`):
   Proves discrete convexity `(a - 1).choose s + (b + 1).choose s ≤ a.choose s + b.choose s` for
   `b + 1 < a`, minimizing `∑_{i ∈ I} (d i).choose s` at fixed total degree `E = ∑ d_i` via
   balanced `{q, q + 1}` distributions, and deriving the sharp falling-factorial lower bound
   `n * (E / n - (s - 1))^s ≤ s! * ∑ (d i).choose s` (for `E ≥ (s - 1) * n`).
2. **Bipartite Zarankiewicz / Kővári–Sós–Turán Theorem (1954)** (`zarankiewicz_binomial_bound`,
   `zarankiewicz_real_bound`):
   Any bipartite relation `E ⊆ A × B` (`|A| = m, |B| = n`) containing no `K_{s, t}` (`s, t ≥ 1`)
   satisfies `∑_{b ∈ B} (deg b).choose s ≤ (t - 1) * m.choose s` and
   `|E| ≤ (t - 1)^(1/s) * m * n^(1 - 1/s) + (s - 1) * n`.
3. **Undirected Kővári–Sós–Turán Theorem (`ex(n, K_{s, t})`)** (`kovari_sos_turan_theorem`):
   Every `K_{s, t}`-free finite simple graph on `n` vertices satisfies
   `|E(G)| ≤ (1 / 2) * (t - 1)^(1/s) * n^(2 - 1/s) + ((s - 1) / 2) * n`.
4. **Reiman's Exact `C₄`-Free Bound (1958)** (`reiman_c4_free_quadratic`, `reiman_c4_free_sqrt`) &
   **Point-Line Incidence Bound** (`point_line_incidence_bound`):
   Every `C₄`-free graph on `n` vertices satisfies `4 |E|^2 - 2 n |E| ≤ n^2 (n - 1)` and
   `|E| ≤ (n / 4) * (1 + √(4n - 3))`; every linear point-line incidence system `(P, L)` satisfies
   `∑_{ℓ ∈ L} |ℓ| ≤ |P| √|L| + |L|`.
-/

namespace KovariSosTuran

/-! ## Section 1: Discrete Convexity & Real Falling-Factorial Lower Bound for Binomial Sums -/

/-- Exact discrete convexity step for binomial coefficients:
    if `b + 2 ≤ a`, moving `a, b` one step closer decreases or preserves `choose · s`. -/
lemma choose_step_le (s a b : ℕ) (hba : b + 2 ≤ a) :
    (a - 1).choose s + (b + 1).choose s ≤ a.choose s + b.choose s := by
  cases s with
  | zero => simp
  | succ s =>
    have ha : a = (a - 1) + 1 := by omega
    have h1 : a.choose (s + 1) = (a - 1).choose s + (a - 1).choose (s + 1) := by
      conv_lhs => rw [ha]
      exact Nat.choose_succ_succ (a - 1) s
    rw [h1, Nat.choose_succ_succ b s]
    have hle : b.choose s ≤ (a - 1).choose s := Nat.choose_le_choose s (by omega)
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- **Exact Balanced-Minimum Binomial Sum Inequality**:
    For ANY finite family `d : ι → ℕ` on `I : Finset ι` with `I.card = n ≥ 1` and total sum
    `E = ∑ i ∈ I, d i`, writing `E = n * q + r` (`q = E / n`, `r = E % n`), the balanced
    distribution attains the exact minimum of `∑ i ∈ I, (d i).choose s`:
    `(n - r) * q.choose s + r * (q + 1).choose s ≤ ∑ i ∈ I, (d i).choose s`. -/
theorem sum_choose_ge_balanced {ι : Type*} [DecidableEq ι] (I : Finset ι) (s : ℕ) :
    ∀ (d : ι → ℕ),
      let n := I.card
      let E := ∑ i ∈ I, d i
      let q := E / n
      let r := E % n
      (n - r) * q.choose s + r * (q + 1).choose s ≤ ∑ i ∈ I, (d i).choose s := by
  by_cases hI : I = ∅
  · intro d; subst hI; simp
  · have hn_pos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
    -- Strong induction on the variance potential `Φ(d) = ∑ i ∈ I, (d i)^2`!
    suffices h : ∀ (P : ℕ) (d : ι → ℕ), ∑ i ∈ I, (d i) ^ 2 = P →
        (I.card - (∑ i ∈ I, d i) % I.card) * ((∑ i ∈ I, d i) / I.card).choose s +
        ((∑ i ∈ I, d i) % I.card) * ((∑ i ∈ I, d i) / I.card + 1).choose s ≤
        ∑ i ∈ I, (d i).choose s from fun d => h _ d rfl
    intro P
    induction P using Nat.strong_induction_on with
    | ind P ih =>
      intro d hP
      by_cases hspread : ∃ a ∈ I, ∃ b ∈ I, d b + 2 ≤ d a
      · -- Perform a smoothing step `a ↦ d a - 1`, `b ↦ d b + 1`: preserves `∑ d`, strictly lowers `∑ d^2`, decreases `∑ choose`!
        obtain ⟨a, ha, b, hb, hba⟩ := hspread
        have hab : a ≠ b := fun heq => by subst heq; omega
        let d' : ι → ℕ := fun i =>
          if i = a then d a - 1 else if i = b then d b + 1 else d i
        have hsum_eq : ∑ i ∈ I, d' i = ∑ i ∈ I, d i := by
          have h1 := Finset.add_sum_erase I d ha
          have h2 := Finset.add_sum_erase (I.erase a) d (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
          have h1' := Finset.add_sum_erase I d' ha
          have h2' := Finset.add_sum_erase (I.erase a) d' (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
          have hrest : ∑ i ∈ (I.erase a).erase b, d' i = ∑ i ∈ (I.erase a).erase b, d i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne_b := (Finset.mem_erase.mp hi).1
            have hne_a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [d', hne_a, hne_b]
          have hda : d' a = d a - 1 := by simp [d']
          have hdb : d' b = d b + 1 := by simp [d', hab.symm]
          omega
        have hsq_lt : ∑ i ∈ I, (d' i) ^ 2 < P := by
          rw [← hP]
          have h1 := Finset.add_sum_erase I (fun i => (d i) ^ 2) ha
          have h2 := Finset.add_sum_erase (I.erase a) (fun i => (d i) ^ 2) (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
          have h1' := Finset.add_sum_erase I (fun i => (d' i) ^ 2) ha
          have h2' := Finset.add_sum_erase (I.erase a) (fun i => (d' i) ^ 2) (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
          have hrest : ∑ i ∈ (I.erase a).erase b, (d' i) ^ 2 = ∑ i ∈ (I.erase a).erase b, (d i) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne_b := (Finset.mem_erase.mp hi).1
            have hne_a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [d', hne_a, hne_b]
          have hda : d' a = d a - 1 := by simp [d']
          have hdb : d' b = d b + 1 := by simp [d', hab.symm]
          have hstep_sq : (d a - 1) ^ 2 + (d b + 1) ^ 2 < (d a) ^ 2 + (d b) ^ 2 := by
            zify [show 1 ≤ d a by omega]
            nlinarith
          rw [hda] at h1'
          rw [hdb] at h2'
          omega
        have hch_le : ∑ i ∈ I, (d' i).choose s ≤ ∑ i ∈ I, (d i).choose s := by
          have h1 := Finset.add_sum_erase I (fun i => (d i).choose s) ha
          have h2 := Finset.add_sum_erase (I.erase a) (fun i => (d i).choose s) (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
          have h1' := Finset.add_sum_erase I (fun i => (d' i).choose s) ha
          have h2' := Finset.add_sum_erase (I.erase a) (fun i => (d' i).choose s) (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
          have hrest : ∑ i ∈ (I.erase a).erase b, (d' i).choose s = ∑ i ∈ (I.erase a).erase b, (d i).choose s := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne_b := (Finset.mem_erase.mp hi).1
            have hne_a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [d', hne_a, hne_b]
          have hda : d' a = d a - 1 := by simp [d']
          have hdb : d' b = d b + 1 := by simp [d', hab.symm]
          have hcs := choose_step_le s (d a) (d b) hba
          rw [hda] at h1'
          rw [hdb] at h2'
          omega
        have hih := ih _ hsq_lt d' rfl
        rw [hsum_eq] at hih
        exact le_trans hih hch_le
      · -- Already balanced: every two values differ by `≤ 1`, so `d` takes only `{m, m + 1}` -> EXACT equality!
        push Not at hspread
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hn_pos
        let m := (I.image d).min' (Finset.Nonempty.image ⟨i₀, hi₀⟩ d)
        have hm_le : ∀ i ∈ I, m ≤ d i := fun i hi =>
          Finset.min'_le _ _ (Finset.mem_image_of_mem d hi)
        have hm_ex : ∃ b ∈ I, d b = m := by
          have hm_in := Finset.min'_mem (I.image d) (Finset.Nonempty.image ⟨i₀, hi₀⟩ d)
          exact Finset.mem_image.mp hm_in
        obtain ⟨b₀, hb₀, hdb₀⟩ := hm_ex
        have hle_m1 : ∀ i ∈ I, d i ≤ m + 1 := fun i hi => by
          have := hspread i hi b₀ hb₀; omega
        let S0 := I.filter (fun i => d i = m)
        let S1 := I.filter (fun i => d i = m + 1)
        have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun i h0 h1 => by
          have e0 := (Finset.mem_filter.mp h0).2
          have e1 := (Finset.mem_filter.mp h1).2
          omega
        have hunion : S0 ∪ S1 = I := by
          ext i; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
          · intro hi
            have h1 := hm_le i hi; have h2 := hle_m1 i hi
            by_cases h : d i = m
            · exact Or.inl ⟨hi, h⟩
            · exact Or.inr ⟨hi, by omega⟩
        have hcard_split : S0.card + S1.card = I.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hS0_pos : 0 < S0.card :=
          Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hdb₀⟩⟩
        have hS1_lt : S1.card < I.card := by omega
        have hE_eq : ∑ i ∈ I, d i = I.card * m + S1.card := by
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj]
          have h0 : ∑ i ∈ S0, d i = S0.card * m := by
            rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
          have h1 : ∑ i ∈ S1, d i = S1.card * (m + 1) := by
            rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
          rw [h0, h1]
          have : S0.card * m + S1.card * (m + 1) = (S0.card + S1.card) * m + S1.card := by ring
          rw [this, hcard_split]
        have hq_eq : (∑ i ∈ I, d i) / I.card = m := by
          rw [hE_eq, add_comm, Nat.add_mul_div_left _ _ hn_pos, Nat.div_eq_of_lt hS1_lt, zero_add]
        have hr_eq : (∑ i ∈ I, d i) % I.card = S1.card := by
          rw [hE_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS1_lt]
        have hch_eq : ∑ i ∈ I, (d i).choose s = S0.card * m.choose s + S1.card * (m + 1).choose s := by
          rw [← hunion, Finset.sum_union hdisj]
          have h0 : ∑ i ∈ S0, (d i).choose s = S0.card * m.choose s := by
            rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const, smul_eq_mul]
          have h1 : ∑ i ∈ S1, (d i).choose s = S1.card * (m + 1).choose s := by
            rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const, smul_eq_mul]
          rw [h0, h1]
        rw [hq_eq, hr_eq, hch_eq]
        have hsub_eq : I.card - S1.card = S0.card := by omega
        rw [hsub_eq]

/-- Auxiliary real convexity inequality: on `[s - 1, ∞)`, `(x - (s - 1))^s ≤ (1 - t) * q!/(q-s)! + t * (q+1)!/(q+1-s)!`
    where `x = q + t` (`0 ≤ t ≤ 1`). Even cleaner: `(x - (s - 1))^s` is convex on `[s - 1, ∞)` AND
    for EVERY `k : ℕ` with `k ≥ s - 1`, `((k : ℝ) - (s - 1))^s ≤ (s.factorial : ℝ) * (k.choose s : ℝ)`! -/
lemma pow_sub_le_factorial_choose (s k : ℕ) (hk : s ≤ k + 1) :
    ((k : ℝ) - ((s - 1 : ℕ) : ℝ)) ^ s ≤ (s.factorial : ℝ) * (k.choose s : ℝ) := by
  have hdesc : (s.factorial : ℝ) * (k.choose s : ℝ) = (Nat.descFactorial k s : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k s).symm
  rw [hdesc]
  have hbase_nn : 0 ≤ (k : ℝ) - ((s - 1 : ℕ) : ℝ) := by
    have : ((s - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  suffices h : ∀ r ≤ s, ((k : ℝ) - ((s - 1 : ℕ) : ℝ)) ^ r ≤ (Nat.descFactorial k r : ℝ) from h s le_rfl
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((k - r : ℕ) : ℝ)]
    have hkr : r ≤ k := by omega
    have hsub : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hkr
    rw [hsub]
    have hrle : (r : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact mul_le_mul (ih (by omega)) (by linarith) hbase_nn (Nat.cast_nonneg _)

/-- **Real Kővári–Sós–Turán Convexity Lower Bound**:
    For any `I : Finset ι` (`|I| = n ≥ 1`), `s ≥ 1`, and `d : ι → ℕ` with average `avg = (∑ d_i) / n ≥ s - 1`:
    `n * (avg - (s - 1))^s ≤ s! * ∑ i ∈ I, (d i).choose s`. -/
theorem sum_choose_real_lower {ι : Type*} [DecidableEq ι] (I : Finset ι) {s : ℕ} (hs : 1 ≤ s)
    (d : ι → ℕ) (havg : ((s - 1 : ℕ) : ℝ) * (I.card : ℝ) ≤ ((∑ i ∈ I, d i : ℕ) : ℝ)) :
    (I.card : ℝ) * (((∑ i ∈ I, d i : ℕ) : ℝ) / (I.card : ℝ) - ((s - 1 : ℕ) : ℝ)) ^ s ≤
      (s.factorial : ℝ) * ((∑ i ∈ I, (d i).choose s : ℕ) : ℝ) := by
  by_cases hI : I.card = 0
  · have hIe : I = ∅ := Finset.card_eq_zero.mp hI
    subst hIe; simp
  · have hn_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
    -- Apply `ConvexOn.map_sum_le` to `f(x) = (x - (s - 1))^s` on `Ici (s - 1)`?
    -- Even cleaner (100% elementary, zero Mathlib convexity imports needed!):
    -- Use `sum_choose_ge_balanced` to reduce to just TWO points `q` and `q + 1`, then apply 2-point
    -- convexity of `t ↦ t^s` on `[0, ∞)`: `((1 - λ) a + λ b)^s ≤ (1 - λ) a^s + λ b^s`!
    have hbal := sum_choose_ge_balanced I s d
    set n := I.card
    set E := ∑ i ∈ I, d i
    set q := E / n
    set r := E % n
    have hE_nat : (s - 1) * n ≤ E := by exact_mod_cast havg
    have hq_ge : s - 1 ≤ q := by
      have hdiv := Nat.div_add_mod E n
      have hr_lt : r < n := Nat.mod_lt E (Nat.pos_of_ne_zero hI)
      have hmul : (s - 1) * n ≤ n * q + r := hdiv.symm ▸ hE_nat
      by_contra hlt; push Not at hlt
      have h1 : q + 1 ≤ s - 1 := by omega
      have h2 : n * (q + 1) ≤ n * (s - 1) := Nat.mul_le_mul_left n h1
      nlinarith
    have hbal_r : ((n - r : ℕ) : ℝ) * ((s.factorial : ℝ) * (q.choose s : ℝ)) +
        (r : ℝ) * ((s.factorial : ℝ) * ((q + 1).choose s : ℝ)) ≤
        (s.factorial : ℝ) * ((∑ i ∈ I, (d i).choose s : ℕ) : ℝ) := by
      have h1 : (((n - r) * q.choose s + r * (q + 1).choose s : ℕ) : ℝ) ≤
          ((∑ i ∈ I, (d i).choose s : ℕ) : ℝ) := Nat.cast_le.mpr hbal
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg s.factorial)
      push_cast at h2 ⊢; linarith
    have hpow_q := pow_sub_le_factorial_choose s q (by omega)
    have hpow_q1 := pow_sub_le_factorial_choose s (q + 1) (by omega)
    -- Two-point Jensen for `x ↦ x^s` on `[0, ∞)` with weights `w0 = (n - r)/n`, `w1 = r/n`:
    set a : ℝ := (q : ℝ) - ((s - 1 : ℕ) : ℝ)
    set b : ℝ := ((q + 1 : ℕ) : ℝ) - ((s - 1 : ℕ) : ℝ)
    have ha_nn : 0 ≤ a := by
      dsimp only [a]; have : ((s - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq_ge; linarith
    have hb_nn : 0 ≤ b := by dsimp only [b]; push_cast; linarith
    have hr_le : r ≤ n := le_of_lt (Nat.mod_lt E (Nat.pos_of_ne_zero hI))
    set w0 : ℝ := ((n - r : ℕ) : ℝ) / (n : ℝ)
    set w1 : ℝ := (r : ℝ) / (n : ℝ)
    have hw0_nn : 0 ≤ w0 := by positivity
    have hw1_nn : 0 ≤ w1 := by positivity
    have hw_sum : w0 + w1 = 1 := by
      dsimp only [w0, w1]
      rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hr_le, div_self (ne_of_gt hn_pos)]
    have havg_eq : (E : ℝ) / (n : ℝ) - ((s - 1 : ℕ) : ℝ) = w0 * a + w1 * b := by
      have hEd : (E : ℝ) = (n : ℝ) * (q : ℝ) + (r : ℝ) := by
        have := Nat.div_add_mod E n; exact_mod_cast this.symm
      have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr_le
      dsimp only [w0, w1, a, b]
      rw [hEd, hsub]
      push_cast
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne]; ring
    have hjensen : (w0 * a + w1 * b) ^ s ≤ w0 * a ^ s + w1 * b ^ s :=
      (convexOn_pow s).2 ha_nn hb_nn hw0_nn hw1_nn hw_sum
    have hmul_n : (n : ℝ) * (w0 * a ^ s + w1 * b ^ s) =
        ((n - r : ℕ) : ℝ) * a ^ s + (r : ℝ) * b ^ s := by
      dsimp only [w0, w1]
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne]
    have hcomb1 : (n : ℝ) * ((E : ℝ) / (n : ℝ) - ((s - 1 : ℕ) : ℝ)) ^ s ≤
        ((n - r : ℕ) : ℝ) * a ^ s + (r : ℝ) * b ^ s := by
      rw [havg_eq, ← hmul_n]
      exact mul_le_mul_of_nonneg_left hjensen (le_of_lt hn_pos)
    have hcomb2 : ((n - r : ℕ) : ℝ) * a ^ s + (r : ℝ) * b ^ s ≤
        ((n - r : ℕ) : ℝ) * ((s.factorial : ℝ) * (q.choose s : ℝ)) +
        (r : ℝ) * ((s.factorial : ℝ) * ((q + 1).choose s : ℝ)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hpow_q (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hpow_q1 (Nat.cast_nonneg _))
    linarith

/-! ## Section 2: Bipartite Zarankiewicz & Kővári–Sós–Turán Theorem (1954) -/

/-- A bipartite relation `R : α → β → Prop` is `K_{s, t}`-free on `(A, B)` if no `s`-subset of `A`
    and `t`-subset of `B` are completely adjacent. -/
def IsBipartiteKstFree {α β : Type*} (R : α → β → Prop) (A : Finset α) (B : Finset β) (s t : ℕ) : Prop :=
  ∀ S ⊆ A, S.card = s → ∀ T ⊆ B, T.card = t → ¬ (∀ a ∈ S, ∀ b ∈ T, R a b)

/-- **Zarankiewicz Binomial Double-Counting Bound**:
    If `R` is `K_{s, t}`-free on `(A, B)` (`t ≥ 1`), then counting `s`-stars centered in `B` gives
    `∑ b ∈ B, (A.filter (fun a => R a b)).card.choose s ≤ (t - 1) * A.card.choose s`. -/
theorem zarankiewicz_binomial_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (A : Finset α) (B : Finset β)
    {s t : ℕ} (ht : 1 ≤ t) (hfree : IsBipartiteKstFree R A B s t) :
    ∑ b ∈ B, (A.filter (fun a => R a b)).card.choose s ≤ (t - 1) * A.card.choose s := by
  -- Double-count pairs `(S, b) ∈ (A.powersetCard s) × B` such that `∀ a ∈ S, R a b`!
  have hlhs : ∑ b ∈ B, (A.filter (fun a => R a b)).card.choose s =
      ∑ b ∈ B, ((A.powersetCard s).filter (fun S => ∀ a ∈ S, R a b)).card := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.card_powersetCard]
    congr 1; ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    constructor
    · intro ⟨hsub, hcard⟩
      exact ⟨⟨fun a ha => (hsub ha).1, hcard⟩, fun a ha => (hsub ha).2⟩
    · intro ⟨⟨hsub, hcard⟩, hadj⟩
      exact ⟨fun a ha => ⟨hsub ha, hadj a ha⟩, hcard⟩
  have hswap : ∑ b ∈ B, ((A.powersetCard s).filter (fun S => ∀ a ∈ S, R a b)).card =
      ∑ S ∈ A.powersetCard s, (B.filter (fun b => ∀ a ∈ S, R a b)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hlhs, hswap]
  have hperS : ∀ S ∈ A.powersetCard s, (B.filter (fun b => ∀ a ∈ S, R a b)).card ≤ t - 1 := by
    intro S hS
    obtain ⟨hSA, hScard⟩ := Finset.mem_powersetCard.mp hS
    by_contra hgt; push Not at hgt
    have hge : t ≤ (B.filter (fun b => ∀ a ∈ S, R a b)).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    have hTB : T ⊆ B := Finset.Subset.trans hTsub (Finset.filter_subset _ B)
    exact hfree S hSA hScard T hTB hTcard fun a ha b hb => (Finset.mem_filter.mp (hTsub hb)).2 a ha
  calc ∑ S ∈ A.powersetCard s, (B.filter (fun b => ∀ a ∈ S, R a b)).card
      ≤ ∑ _S ∈ A.powersetCard s, (t - 1) := Finset.sum_le_sum hperS
    _ = (A.powersetCard s).card * (t - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (t - 1) * A.card.choose s := by rw [Finset.card_powersetCard, mul_comm]

/-- **Bipartite Zarankiewicz Real Bound (Kővári–Sós–Turán 1954)**:
    Any `K_{s, t}`-free bipartite relation `R` on `(A, B)` (`|A| = m, |B| = n`, `s, t ≥ 1`)
    has total edge count `E = ∑ b ∈ B, deg_A(b)` satisfying:
    `(E : ℝ) ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ (1 - 1 / (s : ℝ)) + ((s - 1 : ℕ) : ℝ) * (B.card : ℝ)`. -/
theorem zarankiewicz_real_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (A : Finset α) (B : Finset β)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hfree : IsBipartiteKstFree R A B s t) :
    let E := ∑ b ∈ B, (A.filter (fun a => R a b)).card
    (E : ℝ) ≤
      ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ (1 - 1 / (s : ℝ)) +
      ((s - 1 : ℕ) : ℝ) * (B.card : ℝ) := by
  intro E
  by_cases hsmall : (E : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * (B.card : ℝ)
  · have hnn : 0 ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ (1 - 1 / (s : ℝ)) := by
      positivity
    linarith
  · push Not at hsmall
    have hB_pos_nat : 0 < B.card := by
      by_contra h0; push Not at h0
      have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hBe; simp [E] at hsmall
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos_nat
    have hlow := sum_choose_real_lower B hs (fun b => (A.filter (fun a => R a b)).card) (le_of_lt hsmall)
    have hbin := zarankiewicz_binomial_bound R A B ht hfree
    have hfac_choose : (s.factorial : ℝ) * (A.card.choose s : ℝ) ≤ (A.card : ℝ) ^ s := by
      have h1 : s.factorial * A.card.choose s = Nat.descFactorial A.card s :=
        (Nat.descFactorial_eq_factorial_mul_choose A.card s).symm
      have h2 : Nat.descFactorial A.card s ≤ A.card ^ s := Nat.descFactorial_le_pow A.card s
      have h3 : ((s.factorial * A.card.choose s : ℕ) : ℝ) ≤ ((A.card ^ s : ℕ) : ℝ) :=
        Nat.cast_le.mpr (h1.symm ▸ h2)
      push_cast at h3; exact h3
    have hup : (s.factorial : ℝ) * ((∑ b ∈ B, (A.filter (fun a => R a b)).card.choose s : ℕ) : ℝ) ≤
        ((t - 1 : ℕ) : ℝ) * (A.card : ℝ) ^ s := by
      have h1 : ((∑ b ∈ B, (A.filter (fun a => R a b)).card.choose s : ℕ) : ℝ) ≤
          ((t - 1 : ℕ) : ℝ) * (A.card.choose s : ℝ) := by exact_mod_cast hbin
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg s.factorial)
      have h3 := mul_le_mul_of_nonneg_left hfac_choose (Nat.cast_nonneg (t - 1))
      linarith
    -- Now `(B.card) * (E / B.card - (s - 1))^s ≤ (t - 1) * A.card^s` -> take `s`-th root!
    set x : ℝ := (E : ℝ) / (B.card : ℝ) - ((s - 1 : ℕ) : ℝ)
    have hx_pos : 0 < x := by
      dsimp only [x]
      have := (lt_div_iff₀ hB_pos).mpr (by linarith : ((s - 1 : ℕ) : ℝ) * (B.card : ℝ) < (E : ℝ))
      linarith
    have hpow_le : (B.card : ℝ) * x ^ s ≤ ((t - 1 : ℕ) : ℝ) * (A.card : ℝ) ^ s := le_trans hlow hup
    have hpow_div : x ^ s ≤ ((t - 1 : ℕ) : ℝ) * (A.card : ℝ) ^ s / (B.card : ℝ) :=
      (le_div_iff₀ hB_pos).mpr (by linarith)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hinv_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
    have hroot : (x ^ s) ^ (1 / (s : ℝ)) ≤ (((t - 1 : ℕ) : ℝ) * (A.card : ℝ) ^ s / (B.card : ℝ)) ^ (1 / (s : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hpow_div hinv_nn
    have hlhs_r : (x ^ s) ^ (1 / (s : ℝ)) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos), mul_one_div_cancel (ne_of_gt hs_pos), Real.rpow_one]
    have hrhs_r : (((t - 1 : ℕ) : ℝ) * (A.card : ℝ) ^ s / (B.card : ℝ)) ^ (1 / (s : ℝ)) =
        ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (A.card : ℝ) / (B.card : ℝ) ^ (1 / (s : ℝ)) := by
      rw [Real.div_rpow (by positivity) (le_of_lt hB_pos),
        Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.rpow_natCast (A.card : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel (ne_of_gt hs_pos), Real.rpow_one]
    rw [hlhs_r, hrhs_r] at hroot
    have hmulB := mul_le_mul_of_nonneg_right hroot (le_of_lt hB_pos)
    have hB_exp : (B.card : ℝ) / (B.card : ℝ) ^ (1 / (s : ℝ)) = (B.card : ℝ) ^ (1 - 1 / (s : ℝ)) := by
      rw [Real.rpow_sub hB_pos, Real.rpow_one]
    have hE_eq : (E : ℝ) = x * (B.card : ℝ) + ((s - 1 : ℕ) : ℝ) * (B.card : ℝ) := by
      dsimp only [x]; field_simp [ne_of_gt hB_pos]; ring
    have hrhs_eq : (((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (A.card : ℝ) / (B.card : ℝ) ^ (1 / (s : ℝ))) * (B.card : ℝ) =
        ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ^ (1 - 1 / (s : ℝ)) := by
      rw [← hB_exp]; ring
    linarith

/-! ## Section 3: Undirected Kővári–Sós–Turán Theorem (`ex(n, K_{s, t})`) -/

/-- A simple graph `G` is `K_{s, t}`-free if no disjoint `s`-subset `S` and `t`-subset `T`
    have all `s * t` cross-edges present in `G`. -/
def IsKstFree {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∀ S T : Finset V, Disjoint S T → S.card = s → T.card = t → ¬ (∀ u ∈ S, ∀ v ∈ T, G.Adj u v)

/-- **Kővári–Sós–Turán Theorem (1954) (100% from scratch)**:
    Every `K_{s, t}`-free finite simple graph `G` on `n = |V|` vertices (`s, t ≥ 1`) satisfies:
    `|E(G)| ≤ (1 / 2) * (t - 1)^(1/s) * n^(2 - 1/s) + ((s - 1) / 2) * n`. -/
theorem kovari_sos_turan_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hfree : IsKstFree G s t) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 2 : ℝ) * ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) +
      (((s - 1 : ℕ) : ℝ) / 2) * (Fintype.card V : ℝ) := by
  -- Apply `zarankiewicz_real_bound` to `R = G.Adj` on `(Finset.univ, Finset.univ)`!
  -- Because `G` is loopless, any `S, T` with `∀ u ∈ S, ∀ v ∈ T, G.Adj u v` are AUTOMATICALLY disjoint!
  have hbip : IsBipartiteKstFree G.Adj Finset.univ Finset.univ s t := by
    intro S _ hSc T _ hTc hadj
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT =>
      G.ne_of_adj (hadj v hvS v hvT) rfl
    exact hfree S T hdisj hSc hTc hadj
  have hzar := zarankiewicz_real_bound G.Adj Finset.univ Finset.univ hs ht hbip
  have h2E : ∑ b : V, (Finset.univ.filter (fun a => G.Adj a b)).card = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun b _ => ?_
    change _ = (G.neighborFinset b).card
    congr 1; ext a
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [h2E, Finset.card_univ] at hzar
  push_cast at hzar
  by_cases hV0 : Fintype.card V = 0
  · have hE0 : G.edgeFinset.card = 0 := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have h0 : ∑ v : V, G.degree v = 0 := Finset.sum_eq_zero fun v _ => (Fintype.card_eq_zero_iff.mp hV0).elim v
      omega
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) +
        (((s - 1 : ℕ) : ℝ) / 2) * (Fintype.card V : ℝ) := by positivity
    rw [hE0]; simpa using hnn
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
    have hexp : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (1 - 1 / (s : ℝ)) =
        (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) := by
      calc (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (1 - 1 / (s : ℝ))
          = (Fintype.card V : ℝ) ^ (1 : ℝ) * (Fintype.card V : ℝ) ^ (1 - 1 / (s : ℝ)) := by rw [Real.rpow_one]
        _ = (Fintype.card V : ℝ) ^ (1 + (1 - 1 / (s : ℝ))) := (Real.rpow_add hVpos _ _).symm
        _ = (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) := by congr 1; ring
    rw [mul_assoc, hexp] at hzar
    linarith

/-! ## Section 4: Reiman's Exact `C₄`-Free Bound (1958) & Point-Line Incidences -/

/-- **Reiman's Exact `C₄`-Free Quadratic Inequality (1958)**:
    Every `K_{2, 2}`-free (`C₄`-free) finite simple graph on `n` vertices satisfies
    `4 |E|^2 - 2 n |E| ≤ n^2 (n - 1)`. -/
theorem reiman_c4_free_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : IsKstFree G 2 2) :
    4 * (G.edgeFinset.card : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) := by
  by_cases hV0 : Fintype.card V = 0
  · have hE0 : G.edgeFinset.card = 0 := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have h0 : ∑ v : V, G.degree v = 0 := Finset.sum_eq_zero fun v _ => (Fintype.card_eq_zero_iff.mp hV0).elim v
      omega
    simp [hV0, hE0]
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
    have hbip : IsBipartiteKstFree G.Adj Finset.univ Finset.univ 2 2 := by
      intro S _ hSc T _ hTc hadj
      have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT =>
        G.ne_of_adj (hadj v hvS v hvT) rfl
      exact hfree S T hdisj hSc hTc hadj
    have hbin := zarankiewicz_binomial_bound G.Adj Finset.univ Finset.univ (by omega) hbip
    -- Note `2 * choose d 2 = d * (d - 1) = d^2 - d`!
    -- And Cauchy–Schwarz gives `n * ∑ d_i^2 ≥ (∑ d_i)^2 = 4 E^2`!
    have hdeg_eq : ∀ b : V, (Finset.univ.filter (fun a => G.Adj a b)).card = G.degree b := fun b => by
      change _ = (G.neighborFinset b).card; congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    simp_rw [hdeg_eq, Finset.card_univ] at hbin
    have hchoose2 : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k => by
      have := (Nat.descFactorial_eq_factorial_mul_choose k 2).symm
      rw [mul_comm k (k - 1)]
      simpa [Nat.descFactorial_succ] using this
    have hbin2 : ∑ b : V, ((G.degree b : ℝ) ^ 2 - (G.degree b : ℝ)) ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have hterm : ∀ k : ℕ, (2 * k.choose 2 : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := fun k => by
        cases k with
        | zero => simp
        | succ m =>
          have h1 : 2 * (m + 1).choose 2 = (m + 1) * m := hchoose2 (m + 1)
          have h2 : ((2 * (m + 1).choose 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := congrArg Nat.cast h1
          push_cast at h2 ⊢; linarith
      have hl : ∑ b : V, ((G.degree b : ℝ) ^ 2 - (G.degree b : ℝ)) =
          2 * ((∑ b : V, (G.degree b).choose 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => (hterm (G.degree b)).symm
      have hr : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
          2 * ((Fintype.card V).choose 2 : ℝ) := by linarith [hterm (Fintype.card V)]
      rw [hl, hr]
      have hcast : ((∑ b : V, (G.degree b).choose 2 : ℕ) : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ).mpr hbin)
      linarith
    -- Cauchy–Schwarz: `(∑ d_v)^2 ≤ n * ∑ d_v^2`!
    have hcs : ((∑ b : V, (G.degree b : ℝ)) ^ 2) ≤ (Fintype.card V : ℝ) * ∑ b : V, (G.degree b : ℝ) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun b => (G.degree b : ℝ))
      simpa using h
    have hsum_deg : ∑ b : V, (G.degree b : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_sub_distrib, hsum_deg] at hbin2
    rw [hsum_deg] at hcs
    have hmul := mul_le_mul_of_nonneg_left hbin2 (le_of_lt hVpos)
    nlinarith

/-- **Reiman's Explicit `C₄`-Free Square-Root Bound (1958)**:
    For every `C₄`-free finite simple graph `G` on `n ≥ 1` vertices,
    `|E(G)| ≤ (n / 4) * (1 + √(4n - 3))`. -/
theorem reiman_c4_free_sqrt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : IsKstFree G 2 2) :
    (G.edgeFinset.card : ℝ) ≤
      ((Fintype.card V : ℝ) / 4) * (1 + Real.sqrt (4 * (Fintype.card V : ℝ) - 3)) := by
  have hq := reiman_c4_free_quadratic G hfree
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hdisc_nn : 0 ≤ 4 * (Fintype.card V : ℝ) - 3 := by linarith
  -- Complete the square: `(4E - n)^2 = 16E^2 - 8nE + n^2 ≤ 4 n^2 (n - 1) + n^2 = n^2 (4n - 3)`!
  have hsq : (4 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ)) ^ 2 ≤
      ((Fintype.card V : ℝ) * Real.sqrt (4 * (Fintype.card V : ℝ) - 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hdisc_nn]
    nlinarith
  have habs : |4 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ)| ≤
      (Fintype.card V : ℝ) * Real.sqrt (4 * (Fintype.card V : ℝ) - 3) := by
    have h1 := sq_le_sq.mp hsq
    have hnn : 0 ≤ (Fintype.card V : ℝ) * Real.sqrt (4 * (Fintype.card V : ℝ) - 3) := by positivity
    rwa [abs_of_nonneg hnn] at h1
  have hle := (abs_le.mp habs).2
  linarith

/-- **Point-Line Incidence Bound (Linear Spaces)**:
    If a finite family `L` of subsets ("lines") of a finite point set `P` satisfies the linear-space
    axiom (any two distinct points lie on at most one line, i.e., `K_{2, 2}`-free incidence), then
    the total number of point-line incidences satisfies `∑ ℓ ∈ L, |P ∩ ℓ| ≤ |P| * √|L| + |L|`. -/
theorem point_line_incidence_bound {α : Type*} [DecidableEq α]
    (P : Finset α) (L : Finset (Finset α))
    (hlinear : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ →
      ¬ (p₁ ∈ ℓ₁ ∧ p₂ ∈ ℓ₁ ∧ p₁ ∈ ℓ₂ ∧ p₂ ∈ ℓ₂)) :
    ((∑ ℓ ∈ L, (P.filter (fun p => p ∈ ℓ)).card : ℕ) : ℝ) ≤
      (P.card : ℝ) * Real.sqrt (L.card : ℝ) + (L.card : ℝ) := by
  have hbip : IsBipartiteKstFree (fun (p : α) (ℓ : Finset α) => p ∈ ℓ) P L 2 2 := by
    intro S hSP hS2 T hTL hT2 hadj
    obtain ⟨p₁, p₂, hp12, rfl⟩ := Finset.card_eq_two.mp hS2
    obtain ⟨ℓ₁, ℓ₂, hℓ12, rfl⟩ := Finset.card_eq_two.mp hT2
    exact hlinear p₁ (hSP (Finset.mem_insert_self _ _)) p₂ (hSP (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      hp12 ℓ₁ (hTL (Finset.mem_insert_self _ _)) ℓ₂ (hTL (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      hℓ12 ⟨hadj p₁ (Finset.mem_insert_self _ _) ℓ₁ (Finset.mem_insert_self _ _),
            hadj p₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ℓ₁ (Finset.mem_insert_self _ _),
            hadj p₁ (Finset.mem_insert_self _ _) ℓ₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            hadj p₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ℓ₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hzar := zarankiewicz_real_bound (fun (p : α) (ℓ : Finset α) => p ∈ ℓ) P L (by omega) (by omega) hbip
  dsimp only at hzar
  have h1 : (((2 - 1 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ))) = 1 := by norm_num
  have h2 : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have h3 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1, one_mul, h2, h3, one_mul, ← Real.sqrt_eq_rpow] at hzar
  exact hzar

end KovariSosTuran
