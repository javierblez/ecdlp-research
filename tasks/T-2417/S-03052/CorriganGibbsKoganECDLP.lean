import Mathlib

namespace CorriganGibbsKoganECDLP

open Finset BigOperators

/-! ## Section 1: Pure-Rational Finite Power-Mean (Jensen) Inequality -/

/-- Elementary tangent inequality over `ℚ`: for `x, t ≥ 0` and `u ≥ 1`,
    `u * x^(u - 1) * (t - x) + x^u ≤ t^u`. -/
theorem rational_tangent_ineq {x t : ℚ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ∀ {u : ℕ}, 1 ≤ u → (u : ℚ) * x ^ (u - 1) * (t - x) + x ^ u ≤ t ^ u
  | 0, hu => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := rational_tangent_ineq hx ht (u := k + 1) (by omega)
      have hmul : t * (((k + 1 : ℕ) : ℚ) * x ^ k * (t - x) + x ^ (k + 1)) ≤ t * t ^ (k + 1) :=
        mul_le_mul_of_nonneg_left ih ht
      have hsq : 0 ≤ ((k + 1 : ℕ) : ℚ) * x ^ k * (t - x) ^ 2 := by positivity
      have hid :
          t * (((k + 1 : ℕ) : ℚ) * x ^ k * (t - x) + x ^ (k + 1)) -
            (((k + 2 : ℕ) : ℚ) * x ^ (k + 1) * (t - x) + x ^ (k + 2)) =
            ((k + 1 : ℕ) : ℚ) * x ^ k * (t - x) ^ 2 := by
        push_cast; ring
      have hpow : t * t ^ (k + 1) = t ^ (k + 2) := by ring
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub]
      linarith

/-- Weighted finite power-mean (Jensen) inequality over `ℚ`. -/
theorem power_mean_weighted {Ω : Type*} [Fintype Ω]
    (w p : Ω → ℚ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    (hp0 : ∀ ω, 0 ≤ p ω) {u : ℕ} (hu : 1 ≤ u) :
    (∑ ω : Ω, w ω * p ω) ^ u ≤ ∑ ω : Ω, w ω * (p ω) ^ u := by
  set μ : ℚ := ∑ ω : Ω, w ω * p ω
  have hμ0 : 0 ≤ μ := sum_nonneg (fun ω _ => mul_nonneg (hw0 ω) (hp0 ω))
  have hsum :
      ∑ ω : Ω, w ω * ((u : ℚ) * μ ^ (u - 1) * (p ω - μ) + μ ^ u) ≤
        ∑ ω : Ω, w ω * (p ω) ^ u :=
    sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (rational_tangent_ineq hμ0 (hp0 ω) hu) (hw0 ω))
  have hlin :
      ∑ ω : Ω, w ω * ((u : ℚ) * μ ^ (u - 1) * (p ω - μ) + μ ^ u) = μ ^ u := by
    have hexp :
        ∑ ω : Ω, w ω * ((u : ℚ) * μ ^ (u - 1) * (p ω - μ) + μ ^ u) =
          (u : ℚ) * μ ^ (u - 1) * (∑ ω : Ω, w ω * p ω) -
          (u : ℚ) * μ ^ (u - 1) * μ * (∑ ω : Ω, w ω) +
          μ ^ u * (∑ ω : Ω, w ω) := by
      calc ∑ ω : Ω, w ω * ((u : ℚ) * μ ^ (u - 1) * (p ω - μ) + μ ^ u)
          = ∑ ω : Ω, ((u : ℚ) * μ ^ (u - 1) * (w ω * p ω) -
              (u : ℚ) * μ ^ (u - 1) * μ * w ω + μ ^ u * w ω) :=
              sum_congr rfl (fun ω _ => by ring)
        _ = (∑ ω : Ω, (u : ℚ) * μ ^ (u - 1) * (w ω * p ω)) -
              (∑ ω : Ω, (u : ℚ) * μ ^ (u - 1) * μ * w ω) +
              (∑ ω : Ω, μ ^ u * w ω) := by
              rw [sum_add_distrib, sum_sub_distrib]
        _ = (u : ℚ) * μ ^ (u - 1) * (∑ ω : Ω, w ω * p ω) -
              (u : ℚ) * μ ^ (u - 1) * μ * (∑ ω : Ω, w ω) +
              μ ^ u * (∑ ω : Ω, w ω) := by
              rw [← mul_sum, ← mul_sum, ← mul_sum]
    rw [hexp, hw1]; change (u : ℚ) * μ ^ (u - 1) * μ - (u : ℚ) * μ ^ (u - 1) * μ * 1 + μ ^ u * 1 = μ ^ u
    ring
  rw [hlin] at hsum
  exact hsum

/-- Uniform finite power-mean (Jensen) inequality over `ℚ`:
    `((∑ p) / |Ω|)^u ≤ (∑ p^u) / |Ω|`. -/
theorem power_mean_uniform {Ω : Type*} [Fintype Ω] (hΩ : 0 < Fintype.card Ω)
    (p : Ω → ℚ) (hp0 : ∀ ω, 0 ≤ p ω) {u : ℕ} (hu : 1 ≤ u) :
    ((∑ ω : Ω, p ω) / (Fintype.card Ω : ℚ)) ^ u ≤
      (∑ ω : Ω, (p ω) ^ u) / (Fintype.card Ω : ℚ) := by
  have hNpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr hΩ
  have hNne : (Fintype.card Ω : ℚ) ≠ 0 := ne_of_gt hNpos
  let w : Ω → ℚ := fun _ => 1 / (Fintype.card Ω : ℚ)
  have hw0 : ∀ ω, 0 ≤ w ω := fun _ => by positivity
  have hw1 : ∑ ω : Ω, w ω = 1 := by
    simp only [w, sum_const, card_univ, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hNne
  have h := power_mean_weighted w p hw0 hw1 hp0 hu
  have hl : ∑ ω : Ω, w ω * p ω = (∑ ω : Ω, p ω) / (Fintype.card Ω : ℚ) := by
    simp only [w]; rw [← mul_sum]; ring
  have hr : ∑ ω : Ω, w ω * (p ω) ^ u = (∑ ω : Ω, (p ω) ^ u) / (Fintype.card Ω : ℚ) := by
    simp only [w]; rw [← mul_sum]; ring
  rwa [hl, hr] at h

/-! ## Section 2: Exact Finite S-Bit Advice-Partition Power Bound -/

/-- General finite advice-partition power bound over a nonempty `Fintype Ω`. -/
theorem advice_partition_power_bound {Ω A : Type*} [Fintype Ω] [Fintype A]
    (hΩ : 0 < Fintype.card Ω) (a : Ω → A) (W : A → Ω → ℚ)
    (hW0 : ∀ α ω, 0 ≤ W α ω) {u : ℕ} (hu : 1 ≤ u) {B : ℚ}
    (hB : ∀ α : A, (∑ ω : Ω, (W α ω) ^ u) / (Fintype.card Ω : ℚ) ≤ B) :
    ((∑ ω : Ω, W (a ω) ω) / (Fintype.card Ω : ℚ)) ^ u ≤ (Fintype.card A : ℚ) * B := by
  have hNpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr hΩ
  have hjensen := power_mean_uniform hΩ (fun ω => W (a ω) ω) (fun ω => hW0 (a ω) ω) hu
  have hpart :
      (∑ ω : Ω, (W (a ω) ω) ^ u) / (Fintype.card Ω : ℚ) ≤ (Fintype.card A : ℚ) * B := by
    calc (∑ ω : Ω, (W (a ω) ω) ^ u) / (Fintype.card Ω : ℚ)
        ≤ (∑ ω : Ω, ∑ α : A, (W α ω) ^ u) / (Fintype.card Ω : ℚ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
            refine sum_le_sum (fun ω _ => ?_)
            exact single_le_sum (f := fun α : A => (W α ω) ^ u)
              (fun α _ => pow_nonneg (hW0 α ω) u) (mem_univ (a ω))
      _ = (∑ α : A, ∑ ω : Ω, (W α ω) ^ u) / (Fintype.card Ω : ℚ) := by rw [sum_comm]
      _ = ∑ α : A, (∑ ω : Ω, (W α ω) ^ u) / (Fintype.card Ω : ℚ) := sum_div _ _ _
      _ ≤ ∑ _α : A, B := sum_le_sum (fun α _ => hB α)
      _ = (Fintype.card A : ℚ) * B := by rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_trans hjensen hpart

/-- Exact `S`-bit advice specialization (`A = Fin S → Bool`, `|A| = 2^S`):
    `(E_ω[W (a ω) ω])^u ≤ 2^S * B`. -/
theorem advice_bits_power_bound {Ω : Type*} [Fintype Ω]
    (hΩ : 0 < Fintype.card Ω) (S : ℕ) (a : Ω → (Fin S → Bool)) (W : (Fin S → Bool) → Ω → ℚ)
    (hW0 : ∀ α ω, 0 ≤ W α ω) {u : ℕ} (hu : 1 ≤ u) {B : ℚ}
    (hB : ∀ α : Fin S → Bool, (∑ ω : Ω, (W α ω) ^ u) / (Fintype.card Ω : ℚ) ≤ B) :
    ((∑ ω : Ω, W (a ω) ω) / (Fintype.card Ω : ℚ)) ^ u ≤ (2 : ℚ) ^ S * B := by
  have hcard : (Fintype.card (Fin S → Bool) : ℚ) = (2 : ℚ) ^ S := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have h := advice_partition_power_bound hΩ a W hW0 hu hB
  rwa [hcard] at h

/-! ## Section 3: Multi-Instance Sequential u-Stage T-Query Shoup Generic-Group Bound -/

/-- A linear form `a + b * x` over `ZMod r` representing a generic-group handle `[a]P + [b]Q`. -/
abbrev LinForm (r : ℕ) := ZMod r × ZMod r

def evalLin {r : ℕ} (f : LinForm r) (x : ZMod r) : ZMod r := f.1 + f.2 * x

lemma evalLin_eq_const_unique {r : ℕ} [Fact (Nat.Prime r)]
    {f : LinForm r} (hf : f.2 ≠ 0) (c : ZMod r) :
    (univ.filter (fun x : ZMod r => evalLin f x = c)).card ≤ 1 := by
  have hsub : univ.filter (fun x : ZMod r => evalLin f x = c) ⊆ {(c - f.1) / f.2} := by
    intro x hx
    have heq : f.1 + f.2 * x = c := (mem_filter.mp hx).2
    have hmul : f.2 * x = c - f.1 := by
      calc f.2 * x = (f.1 + f.2 * x) - f.1 := by ring
        _ = c - f.1 := by rw [heq]
    have hxeq : x = (c - f.1) / f.2 := by rw [eq_div_iff hf, mul_comm]; exact hmul
    simp [hxeq]
  exact le_trans (card_le_card hsub) (by simp)

lemma evalLin_eq_unique {r : ℕ} [Fact (Nat.Prime r)] {f g : LinForm r} (hfg : f ≠ g) :
    (univ.filter (fun x : ZMod r => evalLin f x = evalLin g x)).card ≤ 1 := by
  by_cases h2 : f.2 = g.2
  · have h1 : f.1 ≠ g.1 := fun h => hfg (Prod.ext h h2)
    have hemp : univ.filter (fun x : ZMod r => evalLin f x = evalLin g x) = ∅ := by
      ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, evalLin, h2]
      intro heq; exact h1 (add_right_cancel heq)
    rw [hemp]; simp
  · have hne : f.2 - g.2 ≠ 0 := sub_ne_zero.mpr h2
    have hrew : univ.filter (fun x : ZMod r => evalLin f x = evalLin g x) =
        univ.filter (fun x : ZMod r => evalLin (f.1 - g.1, f.2 - g.2) x = 0) := by
      ext x; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, evalLin]
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    rw [hrew]
    exact evalLin_eq_const_unique hne 0

lemma card_strict_pairs (m : ℕ) :
    (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = Nat.choose m 2 := by
  have hbij :
      (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card =
      ((univ : Finset (Fin m)).powersetCard 2).card := by
    refine card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
    · intro p hp; rw [mem_powersetCard]
      exact ⟨subset_univ _, card_pair (ne_of_lt (mem_filter.mp hp).2)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22 <;> first | exact Prod.ext h11 h22 | omega
    · intro s hs; rw [mem_powersetCard] at hs
      rcases card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], pair_comm b a⟩
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

/-- Single stage `i` of a sequential `T`-query generic group algorithm over prime `ZMod r`,
    having access to `i * (T + 2)` previously evaluated group elements `prior`.
    Outside intra-stage collisions (distinct forms colliding) and cross-stage collisions
    (non-constant stage forms colliding with `prior`), the stage output is a fixed `defaultOut`. -/
structure StageGGM (r T i : ℕ) where
  prior : Fin (i * (T + 2)) → ZMod r
  forms : Fin (T + 2) → LinForm r
  solve : ZMod r → ZMod r
  defaultOut : ZMod r
  const_outside_bad :
    ∀ x : ZMod r,
      (∀ j₁ j₂ : Fin (T + 2), forms j₁ ≠ forms j₂ →
        evalLin (forms j₁) x ≠ evalLin (forms j₂) x) →
      (∀ (j : Fin (T + 2)) (k : Fin (i * (T + 2))), (forms j).2 ≠ 0 →
        evalLin (forms j) x ≠ prior k) →
      solve x = defaultOut

def stageIntraBad {r T i : ℕ} [NeZero r] (st : StageGGM r T i) : Finset (ZMod r) :=
  univ.filter (fun x : ZMod r =>
    ∃ j₁ j₂ : Fin (T + 2), st.forms j₁ ≠ st.forms j₂ ∧
      evalLin (st.forms j₁) x = evalLin (st.forms j₂) x)

def stageCrossBad {r T i : ℕ} [NeZero r] (st : StageGGM r T i) : Finset (ZMod r) :=
  univ.filter (fun x : ZMod r =>
    ∃ (j : Fin (T + 2)) (k : Fin (i * (T + 2))),
      (st.forms j).2 ≠ 0 ∧ evalLin (st.forms j) x = st.prior k)

lemma stageIntraBad_card_le {r T i : ℕ} [Fact (Nat.Prime r)] (st : StageGGM r T i) :
    (stageIntraBad st).card ≤ Nat.choose (T + 2) 2 := by
  let Pairs := univ.filter (fun p : Fin (T + 2) × Fin (T + 2) => p.1 < p.2)
  let PairBad (p : Fin (T + 2) × Fin (T + 2)) : Finset (ZMod r) :=
    if st.forms p.1 ≠ st.forms p.2 then
      univ.filter (fun x : ZMod r => evalLin (st.forms p.1) x = evalLin (st.forms p.2) x)
    else ∅
  have hsub : stageIntraBad st ⊆ Pairs.biUnion PairBad := by
    intro x hx
    rcases (mem_filter.mp hx).2 with ⟨j₁, j₂, hne, heq⟩
    have hjj : j₁ ≠ j₂ := fun h => by subst h; exact hne rfl
    rcases lt_or_gt_of_ne hjj with hlt | hgt
    · exact mem_biUnion.mpr ⟨(j₁, j₂), by simp [Pairs, hlt], by simp [PairBad, hne, heq]⟩
    · exact mem_biUnion.mpr ⟨(j₂, j₁), by simp [Pairs, hgt], by simp [PairBad, hne.symm, heq.symm]⟩
  calc (stageIntraBad st).card
      ≤ (Pairs.biUnion PairBad).card := card_le_card hsub
    _ ≤ ∑ p ∈ Pairs, (PairBad p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, 1 := sum_le_sum (fun p _ => by
          simp only [PairBad]; split_ifs with hne; exact evalLin_eq_unique hne; simp)
    _ = Nat.choose (T + 2) 2 := by simp [Pairs, card_strict_pairs]

lemma stageCrossBad_card_le {r T i : ℕ} [Fact (Nat.Prime r)] (st : StageGGM r T i) :
    (stageCrossBad st).card ≤ i * (T + 2) ^ 2 := by
  let CrossBad (jk : Fin (T + 2) × Fin (i * (T + 2))) : Finset (ZMod r) :=
    if (st.forms jk.1).2 ≠ 0 then
      univ.filter (fun x : ZMod r => evalLin (st.forms jk.1) x = st.prior jk.2)
    else ∅
  have hsub : stageCrossBad st ⊆ (univ : Finset (Fin (T + 2) × Fin (i * (T + 2)))).biUnion CrossBad := by
    intro x hx
    rcases (mem_filter.mp hx).2 with ⟨j, k, hne, heq⟩
    exact mem_biUnion.mpr ⟨(j, k), mem_univ _, by simp [CrossBad, hne, heq]⟩
  calc (stageCrossBad st).card
      ≤ ((univ : Finset (Fin (T + 2) × Fin (i * (T + 2)))).biUnion CrossBad).card :=
          card_le_card hsub
    _ ≤ ∑ jk : Fin (T + 2) × Fin (i * (T + 2)), (CrossBad jk).card := card_biUnion_le
    _ ≤ ∑ _jk : Fin (T + 2) × Fin (i * (T + 2)), 1 := sum_le_sum (fun jk _ => by
          simp only [CrossBad]; split_ifs with hne
          · exact evalLin_eq_const_unique hne (st.prior jk.2)
          · simp)
    _ = i * (T + 2) ^ 2 := by
          simp [Fintype.card_prod, Fintype.card_fin]; ring

/-- Exact stage-`i` recovery count bound: `≤ 1 + C(T + 2, 2) + i * (T + 2)^2`. -/
theorem stage_recovery_card_le {r T i : ℕ} [Fact (Nat.Prime r)] (st : StageGGM r T i) :
    (univ.filter (fun x : ZMod r => st.solve x = x)).card ≤
      1 + Nat.choose (T + 2) 2 + i * (T + 2) ^ 2 := by
  have hsub : univ.filter (fun x : ZMod r => st.solve x = x) ⊆
      insert st.defaultOut (stageIntraBad st ∪ stageCrossBad st) := by
    intro x hx
    have hsol : st.solve x = x := (mem_filter.mp hx).2
    by_cases h1 : x ∈ stageIntraBad st
    · exact mem_insert_of_mem (mem_union_left _ h1)
    · by_cases h2 : x ∈ stageCrossBad st
      · exact mem_insert_of_mem (mem_union_right _ h2)
      · have hintra : ∀ j₁ j₂ : Fin (T + 2), st.forms j₁ ≠ st.forms j₂ →
            evalLin (st.forms j₁) x ≠ evalLin (st.forms j₂) x :=
          fun j₁ j₂ hne heq => h1 (mem_filter.mpr ⟨mem_univ x, j₁, j₂, hne, heq⟩)
        have hcross : ∀ (j : Fin (T + 2)) (k : Fin (i * (T + 2))), (st.forms j).2 ≠ 0 →
            evalLin (st.forms j) x ≠ st.prior k :=
          fun j k hne heq => h2 (mem_filter.mpr ⟨mem_univ x, j, k, hne, heq⟩)
        have hdef := st.const_outside_bad x hintra hcross
        rw [hsol] at hdef
        exact mem_insert.mpr (Or.inl hdef)
  calc (univ.filter (fun x : ZMod r => st.solve x = x)).card
      ≤ (insert st.defaultOut (stageIntraBad st ∪ stageCrossBad st)).card := card_le_card hsub
    _ ≤ (stageIntraBad st ∪ stageCrossBad st).card + 1 := card_insert_le _ _
    _ ≤ (stageIntraBad st).card + (stageCrossBad st).card + 1 :=
          Nat.add_le_add_right (card_union_le _ _) 1
    _ ≤ Nat.choose (T + 2) 2 + i * (T + 2) ^ 2 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (stageIntraBad_card_le st) (stageCrossBad_card_le st)) 1
    _ = 1 + Nat.choose (T + 2) 2 + i * (T + 2) ^ 2 := by omega

lemma one_add_choose_le_sq (T : ℕ) : 1 + Nat.choose (T + 2) 2 ≤ (T + 2) ^ 2 := by
  have h2 : 2 * Nat.choose (T + 2) 2 = (T + 2) * (T + 1) := by
    rw [Nat.choose_two_right]
    have hsub : T + 2 - 1 = T + 1 := by omega
    rw [hsub]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (T + 2)).two_dvd
  nlinarith

/-- Clean stage-`i` recovery count bound: `≤ (i + 1) * (T + 2)^2`. -/
theorem stage_recovery_card_le_mul {r T i : ℕ} [Fact (Nat.Prime r)] (st : StageGGM r T i) :
    (univ.filter (fun x : ZMod r => st.solve x = x)).card ≤ (i + 1) * (T + 2) ^ 2 := by
  have h1 := stage_recovery_card_le st
  have h2 := one_add_choose_le_sq T
  nlinarith

/-- Exact zero-advice Shoup generic-group lower bound (stage `i = 0`, zero prior points):
    `Pr_x[solve x = x] ≤ (1 + C(T + 2, 2)) / r`. -/
theorem shoup_zero_advice_bound {r T : ℕ} [Fact (Nat.Prime r)] (st : StageGGM r T 0) :
    ((univ.filter (fun x : ZMod r => st.solve x = x)).card : ℚ) / (r : ℚ) ≤
      (1 + (Nat.choose (T + 2) 2 : ℚ)) / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have h := stage_recovery_card_le st
  simp only [zero_mul, add_zero] at h
  apply div_le_div_of_nonneg_right _ (le_of_lt hrpos)
  exact_mod_cast h

/-- Sequential `u`-stage `T`-query generic group algorithm over `(ZMod r)^u`:
    stage `i` may depend arbitrarily on all prior secrets `Fin i → ZMod r`. -/
structure MultiGGM (r T u : ℕ) where
  stage : ∀ i : Fin u, (Fin i.val → ZMod r) → StageGGM r T i.val

def multiSucceeds {r T u : ℕ} (M : MultiGGM r T u) (x : Fin u → ZMod r) : Prop :=
  ∀ i : Fin u, (M.stage i (fun j => x ⟨j.1, lt_trans j.2 i.2⟩)).solve (x i) = x i

instance {r T u : ℕ} (M : MultiGGM r T u) : DecidablePred (multiSucceeds M) :=
  fun x => by unfold multiSucceeds; infer_instance

/-- Prefix restriction of a `(u + 1)`-stage algorithm to its first `u` stages. -/
def MultiGGM.init {r T u : ℕ} (M : MultiGGM r T (u + 1)) : MultiGGM r T u where
  stage i pref := M.stage i.castSucc pref

def snocVec {α : Type*} {u : ℕ} (f : Fin u → α) (a : α) : Fin (u + 1) → α :=
  fun i => if h : i.1 < u then f ⟨i.1, h⟩ else a

lemma snocVec_castSucc {α : Type*} {u : ℕ} (f : Fin u → α) (a : α) (i : Fin u) :
    snocVec f a i.castSucc = f i := by
  simp [snocVec, i.isLt]

lemma snocVec_last {α : Type*} {u : ℕ} (f : Fin u → α) (a : α) :
    snocVec f a (Fin.last u) = a := by
  simp [snocVec]

def piFinSnocEquiv (α : Type*) (u : ℕ) : (Fin (u + 1) → α) ≃ (Fin u → α) × α where
  toFun f := (fun i => f i.castSucc, f (Fin.last u))
  invFun p := snocVec p.1 p.2
  left_inv f := by
    funext i
    by_cases h : i.1 < u
    · simp only [snocVec, h, ↓reduceDIte]; congr 1
    · have hi : i = Fin.last u := Fin.ext (by simp [Fin.last]; omega)
      subst hi; simp [snocVec]
  right_inv p := by
    rcases p with ⟨f, a⟩
    apply Prod.ext
    · funext i; exact snocVec_castSucc f a i
    · exact snocVec_last f a

lemma multiSucceeds_snoc_iff {r T u : ℕ} (M : MultiGGM r T (u + 1))
    (pref : Fin u → ZMod r) (last : ZMod r) :
    multiSucceeds M (snocVec pref last) ↔
      multiSucceeds M.init pref ∧ (M.stage (Fin.last u) pref).solve last = last := by
  have hlt_pref : ∀ (i : Fin u),
      (fun j : Fin i.castSucc.val => snocVec pref last ⟨j.1, lt_trans j.2 i.castSucc.2⟩) =
      (fun j : Fin i.val => pref ⟨j.1, lt_trans j.2 i.2⟩) := fun i => by
    funext j; simp [snocVec, lt_trans j.2 i.2]
  have hlast_pref :
      (fun j : Fin (Fin.last u).val => snocVec pref last ⟨j.1, lt_trans j.2 (Fin.last u).2⟩) = pref := by
    funext j; simp [snocVec, j.isLt]
  constructor
  · intro h
    constructor
    · intro i
      have hi := h i.castSucc
      dsimp only [MultiGGM.init]
      rw [hlt_pref i, snocVec_castSucc] at hi
      exact hi
    · have hl := h (Fin.last u)
      rw [hlast_pref, snocVec_last] at hl
      exact hl
  · rintro ⟨hinit, hlast⟩ i
    refine Fin.lastCases ?_ ?_ i
    · rw [hlast_pref, snocVec_last]; exact hlast
    · intro k
      rw [hlt_pref k, snocVec_castSucc]
      exact hinit k

/-- Weighted multi-instance sequential `u`-stage `T`-query Shoup GGM bound (sharp factorial form):
    for any prior `p : ZMod r → ℚ` with `0 ≤ p x ≤ p_max`,
    `Pr_{x ~ p^u}[M succeeds on all u stages] ≤ u! * ((T + 2)^2 * p_max)^u`. -/
theorem multi_ggm_weighted_factorial_bound {r T : ℕ} [Fact (Nat.Prime r)]
    (p : ZMod r → ℚ) {p_max : ℚ} (hp0 : ∀ x, 0 ≤ p x) (hpmax : ∀ x, p x ≤ p_max) :
    ∀ (u : ℕ) (M : MultiGGM r T u),
      ∑ x ∈ univ.filter (multiSucceeds M), (∏ i : Fin u, p (x i)) ≤
        (Nat.factorial u : ℚ) * (((T : ℚ) + 2) ^ 2 * p_max) ^ u
  | 0, M => by
      have hle : ∑ x ∈ univ.filter (multiSucceeds M), (∏ i : Fin 0, p (x i)) ≤
          ∑ _x : Fin 0 → ZMod r, (1 : ℚ) := by
        calc ∑ x ∈ univ.filter (multiSucceeds M), (∏ i : Fin 0, p (x i))
            = ∑ _x ∈ univ.filter (multiSucceeds M), (1 : ℚ) := by simp
          _ ≤ ∑ _x : Fin 0 → ZMod r, (1 : ℚ) := sum_le_univ_sum_of_nonneg (fun _ => by norm_num)
      have hcard : Fintype.card (Fin 0 → ZMod r) = 1 := by simp
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
      have h1 : ∑ _x : Fin 0 → ZMod r, (1 : ℚ) = 1 := by rw [sum_const, card_univ, hcard]; simp
      linarith
  | u + 1, M => by
      have hpmax0 : 0 ≤ p_max := le_trans (hp0 0) (hpmax 0)
      have hsplit :
          ∑ x ∈ univ.filter (multiSucceeds M), (∏ i : Fin (u + 1), p (x i)) =
            ∑ pref ∈ univ.filter (multiSucceeds M.init),
              (∏ i : Fin u, p (pref i)) *
                (∑ last ∈ univ.filter (fun z : ZMod r => (M.stage (Fin.last u) pref).solve z = z),
                  p last) := by
        rw [sum_filter, ← Equiv.sum_comp (piFinSnocEquiv (ZMod r) u).symm, Fintype.sum_prod_type]
        simp only [piFinSnocEquiv, Equiv.coe_fn_symm_mk]
        rw [sum_filter]
        refine sum_congr rfl (fun pref _ => ?_)
        have hprod : ∀ last : ZMod r,
            ∏ i : Fin (u + 1), p (snocVec pref last i) =
              (∏ i : Fin u, p (pref i)) * p last := by
          intro last
          rw [Fin.prod_univ_castSucc, snocVec_last]
          congr 1
          exact prod_congr rfl (fun i _ => by rw [snocVec_castSucc])
        by_cases hpre : multiSucceeds M.init pref
        · simp only [hpre, ↓reduceIte, sum_filter, mul_sum]
          refine sum_congr rfl (fun last _ => ?_)
          by_cases hl : (M.stage (Fin.last u) pref).solve last = last <;>
            simp [multiSucceeds_snoc_iff, hpre, hl, hprod]
        · simp only [hpre, ↓reduceIte]
          have hzero : ∀ last : ZMod r,
              (if multiSucceeds M (snocVec pref last) then
                ∏ i : Fin (u + 1), p (snocVec pref last i) else 0) = 0 := by
            intro last
            have hnot : ¬ multiSucceeds M (snocVec pref last) := by
              rw [multiSucceeds_snoc_iff]; exact fun h => hpre h.1
            simp [hnot]
          calc ∑ last : ZMod r, (if multiSucceeds M (snocVec pref last) then
                  ∏ i : Fin (u + 1), p (snocVec pref last i) else 0)
              = ∑ _last : ZMod r, (0 : ℚ) := sum_congr rfl (fun last _ => hzero last)
            _ = 0 := sum_const_zero
      rw [hsplit]
      have hstage : ∀ pref : Fin u → ZMod r,
          ∑ last ∈ univ.filter (fun z : ZMod r => (M.stage (Fin.last u) pref).solve z = z), p last ≤
            ((u + 1 : ℕ) : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max := by
        intro pref
        calc ∑ last ∈ univ.filter (fun z : ZMod r => (M.stage (Fin.last u) pref).solve z = z), p last
            ≤ ∑ _last ∈ univ.filter (fun z : ZMod r => (M.stage (Fin.last u) pref).solve z = z), p_max :=
                sum_le_sum (fun z _ => hpmax z)
          _ = ((univ.filter (fun z : ZMod r => (M.stage (Fin.last u) pref).solve z = z)).card : ℚ) * p_max := by
                rw [sum_const, nsmul_eq_mul]
          _ ≤ (((u + 1) * (T + 2) ^ 2 : ℕ) : ℚ) * p_max := by
                apply mul_le_mul_of_nonneg_right _ hpmax0
                exact_mod_cast stage_recovery_card_le_mul (M.stage (Fin.last u) pref)
          _ = ((u + 1 : ℕ) : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max := by push_cast; ring
      have hstep :
          ∑ pref ∈ univ.filter (multiSucceeds M.init),
            (∏ i : Fin u, p (pref i)) *
              (∑ last ∈ univ.filter (fun z : ZMod r => (M.stage (Fin.last u) pref).solve z = z), p last) ≤
          (∑ pref ∈ univ.filter (multiSucceeds M.init), ∏ i : Fin u, p (pref i)) *
            (((u + 1 : ℕ) : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) := by
        rw [sum_mul]
        refine sum_le_sum (fun pref _ => ?_)
        exact mul_le_mul_of_nonneg_left (hstage pref) (prod_nonneg (fun i _ => hp0 (pref i)))
      have ih := multi_ggm_weighted_factorial_bound p hp0 hpmax u M.init
      have hfac_nonneg : 0 ≤ ((u + 1 : ℕ) : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max := by positivity
      calc _ ≤ (Nat.factorial u : ℚ) * (((T : ℚ) + 2) ^ 2 * p_max) ^ u *
                (((u + 1 : ℕ) : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) :=
              le_trans hstep (mul_le_mul_of_nonneg_right ih hfac_nonneg)
        _ = (Nat.factorial (u + 1) : ℚ) * (((T : ℚ) + 2) ^ 2 * p_max) ^ (u + 1) := by
              rw [Nat.factorial_succ, pow_succ]; push_cast; ring

lemma factorial_le_pow : ∀ u : ℕ, Nat.factorial u ≤ u ^ u
  | 0 => by simp
  | u + 1 => by
      rw [Nat.factorial_succ, pow_succ']
      have h1 : Nat.factorial u ≤ u ^ u := factorial_le_pow u
      have h2 : u ^ u ≤ (u + 1) ^ u := Nat.pow_le_pow_left (Nat.le_succ u) u
      exact Nat.mul_le_mul_left (u + 1) (le_trans h1 h2)

/-- Weighted multi-instance sequential `u`-stage `T`-query Shoup GGM bound (CGK form):
    `Pr_{x ~ p^u}[M succeeds on all u stages] ≤ (u * (T + 2)^2 * p_max)^u`. -/
theorem multi_ggm_nonuniform_bound {r T u : ℕ} [Fact (Nat.Prime r)]
    (p : ZMod r → ℚ) {p_max : ℚ} (hp0 : ∀ x, 0 ≤ p x) (hpmax : ∀ x, p x ≤ p_max)
    (M : MultiGGM r T u) :
    ∑ x ∈ univ.filter (multiSucceeds M), (∏ i : Fin u, p (x i)) ≤
      ((u : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) ^ u := by
  have hpmax0 : 0 ≤ p_max := le_trans (hp0 0) (hpmax 0)
  have hfac := multi_ggm_weighted_factorial_bound p hp0 hpmax u M
  have hle : (Nat.factorial u : ℚ) ≤ (u : ℚ) ^ u := by exact_mod_cast factorial_le_pow u
  have hpow0 : 0 ≤ (((T : ℚ) + 2) ^ 2 * p_max) ^ u := by positivity
  calc _ ≤ (Nat.factorial u : ℚ) * (((T : ℚ) + 2) ^ 2 * p_max) ^ u := hfac
    _ ≤ (u : ℚ) ^ u * (((T : ℚ) + 2) ^ 2 * p_max) ^ u := mul_le_mul_of_nonneg_right hle hpow0
    _ = ((u : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) ^ u := by rw [← mul_pow]; congr 1; ring

/-- Uniform multi-instance sequential `u`-stage `T`-query Shoup GGM bound over `(ZMod r)^u`:
    `Pr_x[M succeeds on all u stages] ≤ (u * (T + 2)^2 / r)^u`. -/
theorem multi_ggm_uniform_bound {r T u : ℕ} [Fact (Nat.Prime r)] (M : MultiGGM r T u) :
    ((univ.filter (multiSucceeds M)).card : ℚ) / (r : ℚ) ^ u ≤
      ((u : ℚ) * ((T : ℚ) + 2) ^ 2 / (r : ℚ)) ^ u := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  let p : ZMod r → ℚ := fun _ => 1 / (r : ℚ)
  have hp0 : ∀ x : ZMod r, 0 ≤ p x := fun _ => by positivity
  have hpmax : ∀ x : ZMod r, p x ≤ 1 / (r : ℚ) := fun _ => le_refl _
  have h := multi_ggm_nonuniform_bound p hp0 hpmax M
  have hlhs : ∑ x ∈ univ.filter (multiSucceeds M), (∏ _i : Fin u, p (x _i)) =
      ((univ.filter (multiSucceeds M)).card : ℚ) / (r : ℚ) ^ u := by
    simp only [p, prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul]
    ring
  have hrhs : ((u : ℚ) * ((T : ℚ) + 2) ^ 2 * (1 / (r : ℚ))) ^ u =
      ((u : ℚ) * ((T : ℚ) + 2) ^ 2 / (r : ℚ)) ^ u := by
    congr 1; ring
  rwa [hlhs, hrhs] at h

/-! ## Section 4: Corrigan-Gibbs-Kogan Exact Finite Preprocessing Barrier & Corollaries -/

/-- End-to-end Corrigan-Gibbs-Kogan non-uniform min-entropy preprocessing barrier:
    Given an `S`-bit preprocessing function `a : Ω → (Fin S → Bool)` (`S ≥ 1`) and
    single-instance success probabilities `W α ω` whose `S`-th power average over `ω ∈ Ω`
    is bounded by a sequential `S`-stage `T`-query GGM family `M α ω` under prior `p ≤ p_max`:
      `E_ω[W (a ω) ω] ≤ 2 * S * (T + 2)^2 * p_max`. -/
theorem cgk_min_entropy_barrier {r S T : ℕ} [Fact (Nat.Prime r)]
    {Ω : Type*} [Fintype Ω] (hΩ : 0 < Fintype.card Ω) (hS : 1 ≤ S)
    (p : ZMod r → ℚ) {p_max : ℚ} (hp0 : ∀ x, 0 ≤ p x) (hpmax : ∀ x, p x ≤ p_max)
    (a : Ω → (Fin S → Bool)) (W : (Fin S → Bool) → Ω → ℚ) (hW0 : ∀ α ω, 0 ≤ W α ω)
    (M : (Fin S → Bool) → Ω → MultiGGM r T S)
    (hlink : ∀ α ω, (W α ω) ^ S ≤ ∑ x ∈ univ.filter (multiSucceeds (M α ω)), (∏ i : Fin S, p (x i))) :
    (∑ ω : Ω, W (a ω) ω) / (Fintype.card Ω : ℚ) ≤
      2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max := by
  have hNpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr hΩ
  have hpmax0 : 0 ≤ p_max := le_trans (hp0 0) (hpmax 0)
  have hB : ∀ α : Fin S → Bool,
      (∑ ω : Ω, (W α ω) ^ S) / (Fintype.card Ω : ℚ) ≤
        ((S : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) ^ S := by
    intro α
    rw [div_le_iff₀ hNpos]
    calc ∑ ω : Ω, (W α ω) ^ S
        ≤ ∑ ω : Ω, ((S : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) ^ S :=
            sum_le_sum (fun ω _ => le_trans (hlink α ω) (multi_ggm_nonuniform_bound p hp0 hpmax (M α ω)))
      _ = ((S : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) ^ S * (Fintype.card Ω : ℚ) := by
            rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hpow := advice_bits_power_bound hΩ S a W hW0 hS hB
  have hrhs : (2 : ℚ) ^ S * ((S : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) ^ S =
      (2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max) ^ S := by
    rw [← mul_pow]; congr 1; ring
  rw [hrhs] at hpow
  have hL0 : 0 ≤ (∑ ω : Ω, W (a ω) ω) / (Fintype.card Ω : ℚ) :=
    div_nonneg (sum_nonneg (fun ω _ => hW0 (a ω) ω)) (le_of_lt hNpos)
  have hR0 : 0 ≤ 2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 * p_max := by positivity
  exact (pow_le_pow_iff_left₀ hL0 hR0 (by omega : S ≠ 0)).mp hpow

/-- End-to-end Corrigan-Gibbs-Kogan uniform preprocessing GGM barrier:
    `Pr[succ] ≤ 2 * S * (T + 2)^2 / r`. -/
theorem cgk_uniform_barrier {r S T : ℕ} [Fact (Nat.Prime r)]
    {Ω : Type*} [Fintype Ω] (hΩ : 0 < Fintype.card Ω) (hS : 1 ≤ S)
    (a : Ω → (Fin S → Bool)) (W : (Fin S → Bool) → Ω → ℚ) (hW0 : ∀ α ω, 0 ≤ W α ω)
    (M : (Fin S → Bool) → Ω → MultiGGM r T S)
    (hlink : ∀ α ω, (W α ω) ^ S ≤ ((univ.filter (multiSucceeds (M α ω))).card : ℚ) / (r : ℚ) ^ S) :
    (∑ ω : Ω, W (a ω) ω) / (Fintype.card Ω : ℚ) ≤
      2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  let p : ZMod r → ℚ := fun _ => 1 / (r : ℚ)
  have hlink' : ∀ α ω,
      (W α ω) ^ S ≤ ∑ x ∈ univ.filter (multiSucceeds (M α ω)), (∏ _i : Fin S, p (x _i)) := by
    intro α ω
    have hprod : ∑ x ∈ univ.filter (multiSucceeds (M α ω)), (∏ _i : Fin S, p (x _i)) =
        ((univ.filter (multiSucceeds (M α ω))).card : ℚ) / (r : ℚ) ^ S := by
      simp only [p, prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul]
      ring
    rw [hprod]; exact hlink α ω
  have h := cgk_min_entropy_barrier (p_max := 1 / (r : ℚ)) hΩ hS p
    (fun _ => by positivity) (fun _ => le_refl _) a W hW0 M hlink'
  have hrhs : 2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 * (1 / (r : ℚ)) =
      2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / (r : ℚ) := by ring
  rwa [hrhs] at h

/-- Half-threshold corollary: achieving `Pr[succ] ≥ 1/2` requires `r ≤ 4 * S * (T + 2)^2`. -/
theorem cgk_half_threshold {r S T : ℕ} {Pr : ℚ} (hr : 0 < r)
    (hbound : Pr ≤ 2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / (r : ℚ)) (hPr : (1 : ℚ) / 2 ≤ Pr) :
    (r : ℚ) ≤ 4 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 := by
  have hrq : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  have h1 : (1 : ℚ) / 2 ≤ 2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / (r : ℚ) := le_trans hPr hbound
  rw [le_div_iff₀ hrq] at h1
  linarith

/-- Balanced space-time `Ω(r^(1/3))` corollary: at `S = T` and `Pr[succ] ≥ 1/2`,
    `r ≤ 4 * (T + 2)^3`. -/
theorem cgk_balanced_cube_root {r T : ℕ} {Pr : ℚ} (hr : 0 < r)
    (hbound : Pr ≤ 2 * (T : ℚ) * ((T : ℚ) + 2) ^ 2 / (r : ℚ)) (hPr : (1 : ℚ) / 2 ≤ Pr) :
    (r : ℚ) ≤ 4 * ((T : ℚ) + 2) ^ 3 := by
  have hth := cgk_half_threshold hr hbound hPr
  have hle : (T : ℚ) ≤ (T : ℚ) + 2 := by linarith
  have hsq : (0 : ℚ) ≤ ((T : ℚ) + 2) ^ 2 := by positivity
  nlinarith

/-- Non-tautological zero-advice (`S = 0`) collapse to exact Shoup GGM bound:
    with `S = 0` bits of advice (`Fin 0 → Bool` is a singleton), any `T`-query online generic
    algorithm over `ω ∈ Ω` collapses directly to `Pr[succ] ≤ (1 + C(T + 2, 2)) / r`. -/
theorem cgk_zero_advice_shoup_collapse {r T : ℕ} [Fact (Nat.Prime r)]
    {Ω : Type*} [Fintype Ω] (hΩ : 0 < Fintype.card Ω)
    (a : Ω → (Fin 0 → Bool)) (st : (Fin 0 → Bool) → Ω → StageGGM r T 0) :
    (∑ ω : Ω, ((univ.filter (fun x : ZMod r => (st (a ω) ω).solve x = x)).card : ℚ) / (r : ℚ)) /
      (Fintype.card Ω : ℚ) ≤ (1 + (Nat.choose (T + 2) 2 : ℚ)) / (r : ℚ) := by
  have hNpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := Nat.cast_pos.mpr hΩ
  rw [div_le_iff₀ hNpos]
  calc ∑ ω : Ω, ((univ.filter (fun x : ZMod r => (st (a ω) ω).solve x = x)).card : ℚ) / (r : ℚ)
      ≤ ∑ _ω : Ω, (1 + (Nat.choose (T + 2) 2 : ℚ)) / (r : ℚ) :=
          sum_le_sum (fun ω _ => shoup_zero_advice_bound (st (a ω) ω))
    _ = (1 + (Nat.choose (T + 2) 2 : ℚ)) / (r : ℚ) * (Fintype.card Ω : ℚ) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

end CorriganGibbsKoganECDLP
