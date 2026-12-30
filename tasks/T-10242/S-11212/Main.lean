import Mathlib.Tactic

/-!
# Lean 4 formalization of Shoup's affine-collision counting bound (D-04, T-10242)

Self-contained zero-sorry Lean 4 + Mathlib formalization of the core combinatorial
collision-counting engine of Shoup's Generic Group Model lower bound for ECDLP in a
prime-order cyclic group `ZMod r`.

The main results are:

1. `pairwise_affine_collision_card_le_one`: two distinct affine query pairs collide
   for at most one secret scalar `x ∈ ZMod r`.
2. `union_affine_collision_card_le_choose`: a `q`-query transcript has at most
   `Nat.choose q 2 = q(q-1)/2` collision-inducing secrets.
3. `guess_plus_collision_card_le_choose_add_one`: adding one fallback guess gives
   at most `Nat.choose q 2 + 1` winning secrets.
4. `half_coverage_lower_bound`: if `2*(Nat.choose q 2 + 1) ≥ r`, then
   `q*(q-1)+2 ≥ r`, `q^2+2 ≥ r+q`, and `r-2 ≤ q^2`.

The proof builds on the public verified Lean artifacts S-01609 (T-1182) and S-04002
(T-3325); the exact arithmetic corollaries stated above are added here.
-/

namespace ECDLP.ShoupAffine

open scoped BigOperators

section ShoupGGM



/-- Evaluation of a generic group query `(a, b) ∈ ZMod r × ZMod r` (representing `a • P + b • Q`
    with `Q = x • P`) at secret scalar `x : ZMod r`. -/
def linEval {r : ℕ} (q : ZMod r × ZMod r) (x : ZMod r) : ZMod r :=
  q.1 + q.2 * x

/-- **Unique collision root lemma**: over a prime-order field `ZMod r`, any two linear queries
    with distinct `Q`-coefficients `q₁.2 ≠ q₂.2` collide at the UNIQUE secret scalar
    `x = (q₂.1 - q₁.1) * (q₁.2 - q₂.2)⁻¹`. -/
theorem shoup_linear_collision_unique {r : ℕ} [Fact (Nat.Prime r)]
    (q₁ q₂ : ZMod r × ZMod r) (hb : q₁.2 ≠ q₂.2) (x : ZMod r) :
    linEval q₁ x = linEval q₂ x ↔ x = (q₂.1 - q₁.1) * (q₁.2 - q₂.2)⁻¹ := by
  unfold linEval
  have hne : q₁.2 - q₂.2 ≠ 0 := sub_ne_zero.mpr hb
  constructor
  · intro h
    have hlin : (q₁.2 - q₂.2) * x = q₂.1 - q₁.1 := by linear_combination h
    calc x = (q₁.2 - q₂.2)⁻¹ * ((q₁.2 - q₂.2) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (q₁.2 - q₂.2)⁻¹ * (q₂.1 - q₁.1) := by rw [hlin]
      _ = (q₂.1 - q₁.1) * (q₁.2 - q₂.2)⁻¹ := mul_comm _ _
  · intro hx
    rw [hx]
    have hmul : (q₁.2 - q₂.2) * ((q₂.1 - q₁.1) * (q₁.2 - q₂.2)⁻¹) = q₂.1 - q₁.1 := by
      rw [mul_comm (q₂.1 - q₁.1), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    linear_combination hmul

/-- The set of secret keys `x : ZMod r` causing a collision between queries `q₁` and `q₂`
    (with `q₁.2 ≠ q₂.2`) has cardinality `≤ 1` (in fact `= 1`). -/
theorem shoup_pair_collision_card_le_one {r : ℕ} [Fact (Nat.Prime r)]
    (q₁ q₂ : ZMod r × ZMod r) (hb : q₁.2 ≠ q₂.2) :
    (Finset.univ.filter (fun x : ZMod r => linEval q₁ x = linEval q₂ x)).card ≤ 1 := by
  have hsub :
      Finset.univ.filter (fun x : ZMod r => linEval q₁ x = linEval q₂ x) ⊆
        {(q₂.1 - q₁.1) * (q₁.2 - q₂.2)⁻¹} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_singleton]
    exact (shoup_linear_collision_unique q₁ q₂ hb x).mp hx.2
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Cardinality of strictly ordered index pairs `{(i, j) ∈ Fin q × Fin q | i < j}` is `Nat.choose q 2`. -/
theorem card_strict_pairs_fin (q : ℕ) :
    (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).card = Nat.choose q 2 := by
  have h1 :
      (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).card =
        ∑ j : Fin q, j.val := by
    have hfib :
        Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2) =
          Finset.univ.biUnion (fun j : Fin q =>
            (Finset.univ.filter (fun i : Fin q => i < j)).map
              ⟨fun i => (i, j), fun _ _ h => congrArg Prod.fst h⟩) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hij
        exact ⟨j, i, hij, rfl⟩
      · rintro ⟨a, b, hba, hEq⟩
        cases hEq
        exact hba
    rw [hfib, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.card_map]
      have hlt : (Finset.univ.filter (fun i : Fin q => i < j)).card = j.val := by
        have hbij :
            Finset.univ.filter (fun i : Fin q => i < j) =
              (Finset.range j.val).attach.map
                ⟨fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) j.isLt⟩,
                 fun a b h => by
                   apply Subtype.ext
                   exact congrArg Fin.val h⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_range]
          constructor
          · intro hij
            exact ⟨i.val, hij, Fin.ext rfl⟩
          · rintro ⟨k, hkj, rfl⟩
            exact hkj
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      exact hlt
    · intro j₁ _ j₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact hne (Prod.mk.inj hEq).2.symm
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => k) q, Finset.sum_range_id, Nat.choose_two_right]

/-- The set of "bad" (collision-inducing) secret keys `x : ZMod r` for a `q`-query generic transcript
    `L : Fin q → ZMod r × ZMod r`: keys where some pair `i < j` with `L i ≠ L j` in the `Q`-component
    evaluates to the same group element. -/
def shoupCollisionKeys {r q : ℕ} [NeZero r] (L : Fin q → ZMod r × ZMod r) : Finset (ZMod r) :=
  Finset.univ.filter (fun x : ZMod r =>
    ∃ i j : Fin q, i < j ∧ (L i).2 ≠ (L j).2 ∧ linEval (L i) x = linEval (L j) x)

/-- **Shoup Collision-Set Cardinality Bound**:
    for ANY `q`-query transcript `L`, at most `Nat.choose q 2` secret keys `x ∈ ZMod r`
    induce a nontrivial collision! -/
theorem shoup_collision_keys_card_le {r q : ℕ} [Fact (Nat.Prime r)]
    (L : Fin q → ZMod r × ZMod r) :
    (shoupCollisionKeys L).card ≤ Nat.choose q 2 := by
  set P := Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)
  have hsub :
      shoupCollisionKeys L ⊆
        P.biUnion (fun p =>
          if (L p.1).2 ≠ (L p.2).2 then
            Finset.univ.filter (fun x : ZMod r => linEval (L p.1) x = linEval (L p.2) x)
          else ∅) := by
    intro x hx
    simp only [shoupCollisionKeys, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, j, hij, hb, heq⟩ := hx
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
    rw [if_pos hb]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩
  calc (shoupCollisionKeys L).card
      ≤ (P.biUnion (fun p =>
          if (L p.1).2 ≠ (L p.2).2 then
            Finset.univ.filter (fun x : ZMod r => linEval (L p.1) x = linEval (L p.2) x)
          else ∅)).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (if (L p.1).2 ≠ (L p.2).2 then
          Finset.univ.filter (fun x : ZMod r => linEval (L p.1) x = linEval (L p.2) x)
        else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, 1 := by
        apply Finset.sum_le_sum
        intro p _
        by_cases hb : (L p.1).2 ≠ (L p.2).2
        · rw [if_pos hb]
          exact shoup_pair_collision_card_le_one (L p.1) (L p.2) hb
        · rw [if_neg hb]; simp
    _ = P.card := by simp
    _ = Nat.choose q 2 := card_strict_pairs_fin q

/-- **Shoup Generic Group Model Total Winning-Key Bound**:
    if a `q`-query generic algorithm outputs a single guess `x_guess` when no nontrivial collision
    occurs, the set of winning keys `W ⊆ shoupCollisionKeys L ∪ {x_guess}` satisfies
    `|W| ≤ Nat.choose q 2 + 1`. -/
theorem shoup_winning_keys_card_le {r q : ℕ} [Fact (Nat.Prime r)]
    (L : Fin q → ZMod r × ZMod r) (x_guess : ZMod r)
    (W : Finset (ZMod r)) (hW : W ⊆ shoupCollisionKeys L ∪ {x_guess}) :
    W.card ≤ Nat.choose q 2 + 1 := by
  calc W.card
      ≤ (shoupCollisionKeys L ∪ {x_guess}).card := Finset.card_le_card hW
    _ ≤ (shoupCollisionKeys L).card + ({x_guess} : Finset (ZMod r)).card := Finset.card_union_le _ _
    _ ≤ Nat.choose q 2 + 1 := by
        have h1 := shoup_collision_keys_card_le L
        simp at *
        omega

/-- **Shoup (1997) `Ω(√r)` Query Lower Bound**:
    for any success threshold `ε > 0`, if `((Nat.choose q 2 + 1 : ℕ) : ℝ) / r ≥ ε`, then
    `(q : ℝ)^2 ≥ 2 * ε * r - 2` (in particular, `ε = 1/2` forces `q^2 ≥ r - 2`, i.e., `q = Ω(√r)`!). -/
theorem shoup_ggm_sqrt_lower_bound {r q : ℕ} {ε : ℝ} (hr : 0 < r)
    (hwin : ε ≤ ((Nat.choose q 2 + 1 : ℕ) : ℝ) / (r : ℝ)) :
    2 * ε * (r : ℝ) - 2 ≤ (q : ℝ) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1 : ε * (r : ℝ) ≤ (Nat.choose q 2 : ℝ) + 1 := by
    have := (le_div_iff₀ hr_pos).mp hwin
    push_cast at this
    linarith
  have h2 : 2 * Nat.choose q 2 ≤ q * q := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * (q * (q - 1) / 2) ≤ q * (q - 1) := Nat.mul_div_le (q * (q - 1)) 2
    have hle : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    exact le_trans hdiv hle
  have h2R : 2 * (Nat.choose q 2 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : ((2 * Nat.choose q 2 : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith [show (q : ℝ) * (q : ℝ) = (q : ℝ) ^ 2 by ring]
  linarith

/-- Concrete `ε = 1/2` Shoup GGM bound: succeeding with probability `≥ 1/2` forces `q^2 + 2 ≥ r`. -/
theorem shoup_ggm_half_prob_bound {r q : ℕ} (hr : 0 < r)
    (hwin : (1 : ℝ) / 2 ≤ ((Nat.choose q 2 + 1 : ℕ) : ℝ) / (r : ℝ)) :
    (r : ℝ) - 2 ≤ (q : ℝ) ^ 2 := by
  have h := shoup_ggm_sqrt_lower_bound hr hwin
  linarith



/-! ## Exact task-statement corollaries -/

variable {r q : ℕ} [NeZero r] [Fact (Nat.Prime r)]

/-- Pairwise affine collision uniqueness for distinct coefficient pairs:
the set of secrets colliding for `(a₁,b₁)` and `(a₂,b₂)` has cardinality at most 1. -/
theorem pairwise_affine_collision_card_le_one
    (q₁ q₂ : ZMod r × ZMod r) (hne : q₁ ≠ q₂) :
    (Finset.univ.filter (fun x : ZMod r => linEval q₁ x = linEval q₂ x)).card ≤ 1 := by
  by_cases hb : q₁.2 ≠ q₂.2
  · exact shoup_pair_collision_card_le_one q₁ q₂ hb
  · have hb' : q₁.2 = q₂.2 := by
      by_contra h
      exact hb h
    have ha : q₁.1 ≠ q₂.1 := by
      intro ha'
      exact hne (Prod.ext ha' hb')
    have hzero : (Finset.univ.filter (fun x : ZMod r => linEval q₁ x = linEval q₂ x)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp
      intro hx
      unfold linEval at hx
      have hlin : q₁.1 - q₂.1 = 0 := by
        have hlin' : q₁.1 - q₂.1 = (q₂.2 - q₁.2) * x := by linear_combination hx
        rw [hb'] at hlin'
        simpa using hlin'
      exact ha (sub_eq_zero.mp hlin)
    rw [hzero]
    simp

/-- Pairwise affine collision count is exactly one when the slopes differ. -/
theorem pairwise_affine_collision_card_eq_one
    (q₁ q₂ : ZMod r × ZMod r) (hb : q₁.2 ≠ q₂.2) :
    (Finset.univ.filter (fun x : ZMod r => linEval q₁ x = linEval q₂ x)).card = 1 := by
  have hset : (Finset.univ.filter (fun x : ZMod r => linEval q₁ x = linEval q₂ x)) =
      {(q₂.1 - q₁.1) * (q₁.2 - q₂.2)⁻¹} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact shoup_linear_collision_unique q₁ q₂ hb x
  rw [hset, Finset.card_singleton]

/-- The exact set from the task: secrets inducing a nontrivial collision between
    two distinct affine query pairs. -/
def affineCollisionKeys (L : Fin q → ZMod r × ZMod r) : Finset (ZMod r) :=
  Finset.univ.filter (fun x : ZMod r =>
    ∃ i j : Fin q, i < j ∧ (L i) ≠ (L j) ∧ linEval (L i) x = linEval (L j) x)

/-- The exact task collision set agrees with the slope-distinct version. -/
theorem affineCollisionKeys_eq_slopeCollisionKeys (L : Fin q → ZMod r × ZMod r) :
    affineCollisionKeys L = shoupCollisionKeys L := by
  ext x
  constructor
  · intro hx
    simp only [affineCollisionKeys, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, j, hij, hne, heq⟩ := hx
    simp only [shoupCollisionKeys, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨i, j, hij, ?_, heq⟩
    unfold linEval at heq
    refine fun hb' => ?_
    have ha : (L i).1 = (L j).1 := by
      have hlin : (L i).1 - (L j).1 = 0 := by
        calc
          (L i).1 - (L j).1 = (L j).2 * x - (L i).2 * x := by linear_combination heq
          _ = 0 := by rw [hb']; ring
      exact sub_eq_zero.mp hlin
    exact hne (Prod.ext ha hb')
  · intro hx
    simp only [shoupCollisionKeys, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, j, hij, hb, heq⟩ := hx
    simp only [affineCollisionKeys, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨i, j, hij, ?_, heq⟩
    intro hpair
    exact hb (by rw [hpair])

/-- Union collision cardinality bound: at most `Nat.choose q 2 = q(q-1)/2` secrets
    induce a nontrivial collision. -/
theorem union_affine_collision_card_le_choose (L : Fin q → ZMod r × ZMod r) :
    (affineCollisionKeys L).card ≤ Nat.choose q 2 := by
  rw [affineCollisionKeys_eq_slopeCollisionKeys]
  exact shoup_collision_keys_card_le L

/-- The task's fallback-guess winning set. -/
def guessPlusCollisionKeys (L : Fin q → ZMod r × ZMod r) (x₀ : ZMod r) : Finset (ZMod r) :=
  affineCollisionKeys L ∪ {x₀}

/-- Guess-plus-collision union bound: at most `Nat.choose q 2 + 1` winning secrets. -/
theorem guess_plus_collision_card_le_choose_add_one
    (L : Fin q → ZMod r × ZMod r) (x₀ : ZMod r) :
    (guessPlusCollisionKeys L x₀).card ≤ Nat.choose q 2 + 1 := by
  simp only [guessPlusCollisionKeys]
  calc
    (affineCollisionKeys L ∪ {x₀}).card
        ≤ (affineCollisionKeys L).card + ({x₀} : Finset (ZMod r)).card :=
          Finset.card_union_le _ _
    _ ≤ Nat.choose q 2 + 1 := by
        have h1 := union_affine_collision_card_le_choose L
        have h2 : ({x₀} : Finset (ZMod r)).card = 1 := by simp
        omega

/-- Square-root query lower bound from half coverage: if
`2 * (Nat.choose q 2 + 1) ≥ r`, then `q*(q-1)+2 ≥ r`,
`q^2+2 ≥ r+q`, and `r-2 ≤ q^2`. -/
theorem half_coverage_lower_bound (hr : 0 < r)
    (h : 2 * (Nat.choose q 2 + 1) ≥ r) :
    q * (q - 1) + 2 ≥ r ∧ q ^ 2 + 2 ≥ r + q ∧ r - 2 ≤ q ^ 2 := by
  have h2c : 2 * Nat.choose q 2 ≤ q * (q - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_le (q * (q - 1)) 2
  have h1 : r ≤ q * (q - 1) + 2 := by omega
  have h2 : r ≤ q ^ 2 + 2 := by
    have hle1 : q * (q - 1) ≤ q ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left q (Nat.sub_le q 1)
    omega
  have h3 : r + q ≤ q ^ 2 + 2 := by
    have hstep : r + q ≤ q * (q - 1) + 2 + q := Nat.add_le_add_right h1 q
    have hq : q * (q - 1) + q = q * q := by
      rcases q with _|q
      · simp
      · rw [Nat.succ_sub_one]
        ring
    have hrewrite : q * (q - 1) + 2 + q = q ^ 2 + 2 := by
      calc
        q * (q - 1) + 2 + q = (q * (q - 1) + q) + 2 := by omega
        _ = q * q + 2 := by rw [hq]
        _ = q ^ 2 + 2 := by rw [pow_two]
    exact hstep.trans_eq hrewrite
  have h4 : r - 2 ≤ q ^ 2 := by
    have := Nat.sub_le_sub_right h2 2
    simpa using this
  exact ⟨h1, h3, h4⟩

end ShoupGGM

end ECDLP.ShoupAffine
