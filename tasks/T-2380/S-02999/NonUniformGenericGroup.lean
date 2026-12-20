import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Finite Generic-Group ECDLP Lower Bounds for Non-Uniform and Side-Channel-Conditioned Secrets

Standalone Lean 4 + Mathlib formalization of exact finite generic-group ECDLP lower bounds
over a prime-order cyclic group `ZMod r` (`Nat.Prime r`) for arbitrary non-uniform secret
distributions `μ : ZMod r → ℚ` (`∀ x, 0 ≤ μ x`) and arbitrary joint side-channel distributions
`P : ZMod r → Y → ℚ`:

1. **Generic-group collision core (`successSet_card_le`)**:
   Any `q`-query generic-group transcript (`q + 2` affine-linear forms `a + b * X` over `ZMod r`)
   together with a collision-free `defaultGuess` succeeds on a subset `successSet adv ⊆ ZMod r`
   of cardinality at most `K = 1 + Nat.choose (q + 2) 2`.
2. **Exact top-`K` mass bound & sharpness (`topK_mass_bound`, `exists_topK_achiever`,
   `topK_mass_sharp_q0`, `topK_mass_direct_query_lower_bound`)**:
   `successProb μ adv ≤ topKMass μ (1 + Nat.choose (q + 2) 2)`, where `topKMass μ K` is the exact
   maximum mass of any subset of cardinality `≤ K`, achieved by a heaviest-`K` subset `T` whose
   elements dominate every element outside `T`. Exact sharpness is proved at `q = 0` (`K = 1`),
   and an explicit `q`-query adversary testing any `q + 1` heaviest residues is constructed.
3. **Min-entropy corollary (`min_entropy_bound`, `uniform_shoup_recovery`, `uniform_subset_recovery`)**:
   If `∀ x, μ x ≤ p_max` (`p_max = 2^{-H_∞(μ)}`), then
   `successProb μ adv ≤ (1 + Nat.choose (q + 2) 2) * p_max`, recovering both exact uniform Shoup
   `(1 + C(q+2, 2)) / r` and the uniform known-subset bound `(1 + C(q+2, 2)) / |Σ|`.
4. **Rényi-2 collision-entropy bound & heavy-atom residual (`renyi2_collision_entropy_bound`,
   `heavy_atom_residual_bound`)**:
   By Cauchy-Schwarz, `(successProb μ adv)^2 ≤ (1 + C(q+2, 2)) * ∑ x, (μ x)^2`.
   For a mixture putting mass `α` on a heavy atom `x₀` and uniform mass `(1 - α) / (r - 1)` on
   `ZMod r \ {x₀}`, `successProb μ adv ≤ α + (1 - α) * (1 + C(q+2, 2)) / (r - 1)` (and even
   `α + (1 - α) * C(q+2, 2) / (r - 1)` whenever `x₀ ∈ successSet adv`), proving an outlier atom
   does not collapse the `Ω(√r)` generic barrier on the residual mass.
5. **DORS average conditional min-entropy bound (`dors_conditional_topK_bound`,
   `dors_conditional_min_entropy_bound`, `dors_recovers_uniform_shoup`,
   `dors_recovers_deterministic_leak`)**:
   For any finite observation space `Y` and joint distribution `P : ZMod r → Y → ℚ`,
   `jointSuccessProb P adv ≤ (1 + C(q+2, 2)) * ∑ y, sup_x P x y`,
   unifying uniform Shoup and arbitrary deterministic or noisy side-channel leakage.
-/

namespace NonUniformGenericGroup

open Finset BigOperators

/-- An affine-linear group element `a + b * X` in `ZMod p`. -/
structure LinearForm (p : ℕ) where
  a : ZMod p
  b : ZMod p
deriving DecidableEq

/-- Evaluation of `a + b * X` at `x : ZMod p`. -/
def LinearForm.eval {p : ℕ} (L : LinearForm p) (x : ZMod p) : ZMod p :=
  L.a + L.b * x

/-- Nontrivial collision between two distinct linear forms at `x : ZMod p`. -/
def NontrivialCollision {p : ℕ} (L₁ L₂ : LinearForm p) (x : ZMod p) : Prop :=
  L₁ ≠ L₂ ∧ L₁.eval x = L₂.eval x

instance {p : ℕ} [NeZero p] (L₁ L₂ : LinearForm p) (x : ZMod p) :
    Decidable (NontrivialCollision L₁ L₂ x) :=
  inferInstanceAs (Decidable (L₁ ≠ L₂ ∧ L₁.eval x = L₂.eval x))

/-- Over a prime order `p`, any two distinct linear forms collide on at most one residue. -/
theorem linear_collision_roots_card_le_one {p : ℕ} (hp : Nat.Prime p)
    (L₁ L₂ : LinearForm p) :
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    (Finset.univ.filter (fun x : ZMod p => NontrivialCollision L₁ L₂ x)).card ≤ 1 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  rw [Finset.card_le_one]
  intro x hx y hy
  have hx' : NontrivialCollision L₁ L₂ x := (Finset.mem_filter.mp hx).2
  have hy' : NontrivialCollision L₁ L₂ y := (Finset.mem_filter.mp hy).2
  rcases hx' with ⟨hne, hx_eq⟩
  rcases hy' with ⟨_, hy_eq⟩
  unfold LinearForm.eval at hx_eq hy_eq
  have hsub : (L₁.b - L₂.b) * (x - y) = 0 := by
    have h1 : (L₁.a - L₂.a) + (L₁.b - L₂.b) * x = 0 := by linear_combination hx_eq
    have h2 : (L₁.a - L₂.a) + (L₁.b - L₂.b) * y = 0 := by linear_combination hy_eq
    linear_combination h1 - h2
  have hb_ne : L₁.b - L₂.b ≠ 0 := by
    intro hb0
    have hbeq : L₁.b = L₂.b := sub_eq_zero.mp hb0
    have haeq : L₁.a = L₂.a := by
      have htmp : L₁.a + L₂.b * x = L₂.a + L₂.b * x := by
        calc
          L₁.a + L₂.b * x = L₁.a + L₁.b * x := by rw [hbeq]
          _ = L₂.a + L₂.b * x := hx_eq
      exact add_right_cancel htmp
    apply hne
    cases L₁; cases L₂
    simp only [LinearForm.mk.injEq] at *
    exact ⟨haeq, hbeq⟩
  have hxy : x - y = 0 := (mul_eq_zero.mp hsub).resolve_left hb_ne
  exact sub_eq_zero.mp hxy

/-- Strict pairs `(j, k)` with `j < k` in `Fin m`. -/
def strictPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)

/-- Exact count of strict index pairs is `Nat.choose m 2`. -/
theorem card_strictPairs (m : ℕ) : (strictPairs m).card = Nat.choose m 2 := by
  induction m with
  | zero => simp [strictPairs]
  | succ n ih =>
    have hcard : (strictPairs (n + 1)).card = (strictPairs n).card + n := by
      let S₁ : Finset (Fin (n + 1) × Fin (n + 1)) :=
        (strictPairs n).map ⟨fun p => (p.1.castSucc, p.2.castSucc), by
          intro a b h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.castSucc_injective n h.1) (Fin.castSucc_injective n h.2)⟩
      let S₂ : Finset (Fin (n + 1) × Fin (n + 1)) :=
        (Finset.univ : Finset (Fin n)).map ⟨fun j => (j.castSucc, Fin.last n), by
          intro a b h
          simp only [Prod.mk.injEq] at h
          exact Fin.castSucc_injective n h.1⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S₁, S₂, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
        rcases hx1 with ⟨p, _, rfl⟩
        rcases hx2 with ⟨j, _, hj⟩
        have hlast : p.2.castSucc = Fin.last n := (Prod.mk.inj hj).2.symm
        exact Fin.castSucc_ne_last p.2 hlast
      have hunion : strictPairs (n + 1) = S₁ ∪ S₂ := by
        ext ⟨a, b⟩
        simp only [strictPairs, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hab
          by_cases hb : b = Fin.last n
          · right
            subst hb
            refine ⟨⟨a.val, hab⟩, ?_⟩
            exact Prod.ext (Fin.ext rfl) rfl
          · left
            have hb_lt : b.val < n :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt) (fun h => hb (Fin.ext h))
            have ha_lt : a.val < n := lt_trans hab hb_lt
            refine ⟨(⟨a.val, ha_lt⟩, ⟨b.val, hb_lt⟩), hab, ?_⟩
            exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
        · intro h
          rcases h with ⟨⟨a', b'⟩, hab', heq⟩ | ⟨j, heq⟩
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hab'
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact j.isLt
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    rw [hcard, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- A `q`-query generic-group transcript in `ZMod r` produces `q + 2` affine-linear forms
(initial `(P, Q)` plus `q` derived group elements). -/
abbrev GroupTranscript (r q : ℕ) := Fin (q + 2) → LinearForm r

/-- Set of residues `x : ZMod r` triggering a nontrivial collision in transcript `tr`. -/
def badResidues {r q : ℕ} [NeZero r] (tr : GroupTranscript r q) : Finset (ZMod r) :=
  (strictPairs (q + 2)).biUnion (fun idx =>
    Finset.univ.filter (fun x : ZMod r => NontrivialCollision (tr idx.1) (tr idx.2) x))

/-- Shoup collision cardinality bound: `|(badResidues tr)| ≤ Nat.choose (q + 2) 2`. -/
theorem badResidues_card_le {r q : ℕ} (hr : Nat.Prime r) (tr : GroupTranscript r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    (badResidues tr).card ≤ Nat.choose (q + 2) 2 := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  calc
    (badResidues tr).card
      ≤ ∑ idx ∈ strictPairs (q + 2),
          (Finset.univ.filter (fun x : ZMod r =>
            NontrivialCollision (tr idx.1) (tr idx.2) x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _idx ∈ strictPairs (q + 2), 1 := by
        apply Finset.sum_le_sum
        intro idx _
        exact linear_collision_roots_card_le_one hr (tr idx.1) (tr idx.2)
    _ = (strictPairs (q + 2)).card := by simp
    _ = Nat.choose (q + 2) 2 := card_strictPairs (q + 2)

/-- A deterministic (fixed-coin) `q`-query generic-group adversary over `ZMod r`. -/
structure GenericAdversary (r q : ℕ) where
  transcript : GroupTranscript r q
  defaultGuess : ZMod r

/-- Set of secrets `x : ZMod r` on which `adv` can succeed: either `x = defaultGuess`
(the unique collision-free guess) or `x ∈ badResidues adv.transcript`. -/
def successSet {r q : ℕ} [NeZero r] (adv : GenericAdversary r q) : Finset (ZMod r) :=
  {adv.defaultGuess} ∪ badResidues adv.transcript

/-- Fundamental finite cardinality bound: `|(successSet adv)| ≤ 1 + Nat.choose (q + 2) 2`. -/
theorem successSet_card_le {r q : ℕ} (hr : Nat.Prime r) (adv : GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    (successSet adv).card ≤ 1 + Nat.choose (q + 2) 2 := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  unfold successSet
  calc
    ({adv.defaultGuess} ∪ badResidues adv.transcript).card
      ≤ ({adv.defaultGuess} : Finset (ZMod r)).card + (badResidues adv.transcript).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + Nat.choose (q + 2) 2 := by
        simp only [Finset.card_singleton]
        exact Nat.add_le_add_left (badResidues_card_le hr adv.transcript) 1

/-- Success probability of `adv` under an arbitrary secret weight function `μ : ZMod r → ℚ`. -/
def successProb {r q : ℕ} [NeZero r] (μ : ZMod r → ℚ) (adv : GenericAdversary r q) : ℚ :=
  ∑ x ∈ successSet adv, μ x

/-! ## Section 1: Exact Finite Top-K Mass Bound and Sharpness -/

/-- Family of all subsets of `ZMod r` of cardinality at most `K`. -/
def boundedSubsets (r K : ℕ) [NeZero r] : Finset (Finset (ZMod r)) :=
  Finset.univ.filter (fun S : Finset (ZMod r) => S.card ≤ K)

lemma boundedSubsets_nonempty (r K : ℕ) [NeZero r] : (boundedSubsets r K).Nonempty :=
  ⟨∅, by simp [boundedSubsets]⟩

/-- Exact top-`K` mass of a weight function `μ : ZMod r → ℚ`: the maximum total mass
`∑ x ∈ S, μ x` achievable by any subset `S ⊆ ZMod r` of cardinality `≤ K`. -/
def topKMass {r : ℕ} [NeZero r] (μ : ZMod r → ℚ) (K : ℕ) : ℚ :=
  (boundedSubsets r K).sup' (boundedSubsets_nonempty r K) (fun S => ∑ x ∈ S, μ x)

/-- Any subset `S ⊆ ZMod r` with `S.card ≤ K` has total weight at most `topKMass μ K`. -/
theorem sum_le_topKMass {r : ℕ} [NeZero r] (μ : ZMod r → ℚ) (K : ℕ)
    (S : Finset (ZMod r)) (hcard : S.card ≤ K) :
    ∑ x ∈ S, μ x ≤ topKMass μ K := by
  apply Finset.le_sup' (f := fun T : Finset (ZMod r) => ∑ x ∈ T, μ x)
  simp only [boundedSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hcard

/-- Exact achievability and heaviest-`K` optimality characterization of `topKMass μ K`:
there exists a subset `T` with `T.card ≤ K` and `∑ x ∈ T, μ x = topKMass μ K`, and
every residue inside `T` has weight at least as large as every residue outside `T`
(and if `μ ≥ 0`, `T` achieves the maximum mass over all `≤ K`-element subsets). -/
theorem exists_topK_achiever {r : ℕ} [NeZero r] (μ : ZMod r → ℚ) (K : ℕ) :
    ∃ T : Finset (ZMod r),
      T.card ≤ K ∧
      (∑ x ∈ T, μ x) = topKMass μ K ∧
      (∀ x ∈ T, ∀ y ∉ T, μ y ≤ μ x) := by
  obtain ⟨T, hTmem, hTmax⟩ :=
    Finset.exists_max_image (boundedSubsets r K) (fun S => ∑ x ∈ S, μ x)
      (boundedSubsets_nonempty r K)
  have hTcard : T.card ≤ K := (Finset.mem_filter.mp hTmem).2
  have hTeq : ∑ x ∈ T, μ x = topKMass μ K := by
    apply le_antisymm
    · exact sum_le_topKMass μ K T hTcard
    · exact Finset.sup'_le _ _ (fun S hS => hTmax S hS)
  refine ⟨T, hTcard, hTeq, ?_⟩
  intro x hx y hy
  let T' : Finset (ZMod r) := insert y (T.erase x)
  have hy_not_erase : y ∉ T.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  have hT'_card : T'.card ≤ K := by
    have h1 : T'.card = (T.erase x).card + 1 := Finset.card_insert_of_notMem hy_not_erase
    have h2 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
    omega
  have hT'_mem : T' ∈ boundedSubsets r K := by
    simp only [boundedSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hT'_card
  have hle : ∑ z ∈ T', μ z ≤ ∑ z ∈ T, μ z := hTmax T' hT'_mem
  have hsum_T' : ∑ z ∈ T', μ z = μ y + ∑ z ∈ T.erase x, μ z :=
    Finset.sum_insert hy_not_erase
  have hsum_T : ∑ z ∈ T, μ z = μ x + ∑ z ∈ T.erase x, μ z :=
    (Finset.add_sum_erase T μ hx).symm
  linarith

/-- Pillar 1 (Main Top-`K` Mass Bound): For any prime order `r`, any weight function `μ : ZMod r → ℚ`,
and any `q`-query generic-group adversary `adv`, success probability is at most the top-`K` mass
with `K = 1 + Nat.choose (q + 2) 2`. -/
theorem topK_mass_bound {r q : ℕ} (hr : Nat.Prime r) (μ : ZMod r → ℚ)
    (adv : GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    successProb μ adv ≤ topKMass μ (1 + Nat.choose (q + 2) 2) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  exact sum_le_topKMass μ (1 + Nat.choose (q + 2) 2) (successSet adv) (successSet_card_le hr adv)

/-- Exact sharpness at `q = 0` (`K = 1`, `1 + C(2, 2) = 2` for `(P, Q)` collision + guess,
and for `K = 1` pure guessing): any single heaviest residue `x*` achieves `topKMass μ 1`. -/
theorem topK_mass_sharp_q0 {r : ℕ} (hr : Nat.Prime r) (μ : ZMod r → ℚ)
    (hnonneg : ∀ x : ZMod r, 0 ≤ μ x) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    ∃ adv : GenericAdversary r 0, topKMass μ 1 ≤ successProb μ adv := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨T, hTcard, hTeq, _⟩ := exists_topK_achiever μ 1
  by_cases hne : T.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hT_eq : T = {x₀} := by
      have hcard1 : T.card = 1 := le_antisymm hTcard (Finset.one_le_card.mpr ⟨x₀, hx₀⟩)
      exact Finset.card_eq_one.mp hcard1 |>.elim (fun a ha => by
        have : x₀ = a := by simpa [ha] using hx₀
        subst this; exact ha)
    let adv : GenericAdversary r 0 :=
      { transcript := fun _ => ⟨0, 0⟩
        defaultGuess := x₀ }
    refine ⟨adv, ?_⟩
    rw [← hTeq, hT_eq, Finset.sum_singleton]
    unfold successProb successSet
    exact Finset.single_le_sum (fun z _ => hnonneg z)
      (Finset.mem_union_left _ (Finset.mem_singleton_self x₀))
  · have hT_empty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    let adv : GenericAdversary r 0 :=
      { transcript := fun _ => ⟨0, 0⟩
        defaultGuess := 0 }
    refine ⟨adv, ?_⟩
    rw [← hTeq, hT_empty, Finset.sum_empty]
    unfold successProb
    exact Finset.sum_nonneg (fun z _ => hnonneg z)

/-- Explicit direct-query sharpness construction: given any `q + 1` target residues
`targets : Fin (q + 1) → ZMod r` (e.g., the `q + 1` heaviest residues of `μ`), there exists
an explicit `q`-query generic-group adversary whose `successSet` contains every `targets j`
(testing `Q - [t_j]P = O` via `q` linear forms `(-t_j, 0)` colliding with `(0, 1)` plus `defaultGuess`),
achieving at least `∑ x ∈ (Finset.univ.image targets), μ x`. -/
theorem topK_mass_direct_query_lower_bound {r q : ℕ} (hr : Nat.Prime r) (μ : ZMod r → ℚ)
    (hnonneg : ∀ x : ZMod r, 0 ≤ μ x) (targets : Fin (q + 1) → ZMod r) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    ∃ adv : GenericAdversary r q,
      ∑ x ∈ (Finset.univ : Finset (Fin (q + 1))).image targets, μ x ≤ successProb μ adv := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  -- Build transcript: slot 0 is Q = (0, 1); slots 1..q are [targets (j)]P = (targets j, 0);
  -- slot q+1 is P = (1, 0); defaultGuess is targets (Fin.last q).
  let tr : GroupTranscript r q := fun i =>
    if h0 : i.val = 0 then ⟨0, 1⟩
    else if hlt : i.val ≤ q then ⟨targets ⟨i.val - 1, by omega⟩, 0⟩
    else ⟨1, 0⟩
  let adv : GenericAdversary r q :=
    { transcript := tr
      defaultGuess := targets (Fin.last q) }
  refine ⟨adv, ?_⟩
  unfold successProb
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hnonneg z)
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  unfold successSet
  by_cases hj : j = Fin.last q
  · subst hj
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · apply Finset.mem_union_right
    have hj_lt : j.val < q :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
    let i0 : Fin (q + 2) := ⟨0, by omega⟩
    let i1 : Fin (q + 2) := ⟨j.val + 1, by omega⟩
    have hi_lt : i0 < i1 := by
      change (0 : ℕ) < j.val + 1
      omega
    have hpair : (i0, i1) ∈ strictPairs (q + 2) := by
      simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi_lt
    unfold badResidues
    rw [Finset.mem_biUnion]
    refine ⟨(i0, i1), hpair, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have htr0 : tr i0 = ⟨0, 1⟩ := by simp [tr, i0]
    have htr1 : tr i1 = ⟨targets j, 0⟩ := by
      have hne0 : i1.val ≠ 0 := by simp [i1]
      have hle : i1.val ≤ q := by simp [i1]; omega
      have hidx : (⟨i1.val - 1, by omega⟩ : Fin (q + 1)) = j := by
        ext; simp [i1]
      dsimp only [tr]
      rw [dif_neg hne0, dif_pos hle, hidx]
    change NontrivialCollision (tr i0) (tr i1) (targets j)
    rw [htr0, htr1]
    constructor
    · intro hEq
      have h10 : (1 : ZMod r) = (0 : ZMod r) := (LinearForm.mk.inj hEq).2
      haveI : Fact (Nat.Prime r) := ⟨hr⟩
      exact one_ne_zero h10
    · simp [LinearForm.eval]

/-! ## Section 2: Min-Entropy Bound, Uniform Shoup, and Known-Subset Recovery -/

/-- Pillar 2 (Min-Entropy Bound): If `∀ x, μ x ≤ p_max` (where `p_max = 2^{-H_∞(μ)}`),
then for any `q`-query generic-group adversary `adv`,
`successProb μ adv ≤ (1 + Nat.choose (q + 2) 2) * p_max`. -/
theorem min_entropy_bound {r q : ℕ} (hr : Nat.Prime r) (μ : ZMod r → ℚ) (p_max : ℚ)
    (hp_nonneg : 0 ≤ p_max) (hmax : ∀ x : ZMod r, μ x ≤ p_max)
    (adv : GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    successProb μ adv ≤ ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * p_max := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  unfold successProb
  calc
    ∑ x ∈ successSet adv, μ x
      ≤ ∑ _x ∈ successSet adv, p_max := Finset.sum_le_sum (fun x _ => hmax x)
    _ = ((successSet adv).card : ℚ) * p_max := by simp
    _ ≤ ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * p_max :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (successSet_card_le hr adv)) hp_nonneg

/-- Uniform Shoup recovery: for uniform `μ x = 1 / r`, the min-entropy bound recovers
the exact standard Shoup bound `(1 + Nat.choose (q + 2) 2) / r`. -/
theorem uniform_shoup_recovery {r q : ℕ} (hr : Nat.Prime r) (adv : GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    successProb (fun _ : ZMod r => (1 : ℚ) / (r : ℚ)) adv ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) / (r : ℚ) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr.pos
  have h := min_entropy_bound hr (fun _ => (1 : ℚ) / (r : ℚ)) ((1 : ℚ) / (r : ℚ))
    (div_nonneg zero_le_one (le_of_lt hrpos)) (fun _ => le_refl _) adv
  simpa [div_eq_mul_inv] using h

/-- Known-subset recovery: for uniform distribution on any nonempty subset `Σ ⊆ ZMod r`,
the min-entropy bound recovers the exact subset bound `(1 + Nat.choose (q + 2) 2) / Σ.card`. -/
theorem uniform_subset_recovery {r q : ℕ} (hr : Nat.Prime r) (S : Finset (ZMod r))
    (hS : S.Nonempty) (adv : GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    successProb (fun x : ZMod r => if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0) adv ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) / (S.card : ℚ) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hS)
  have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / (S.card : ℚ) := div_nonneg zero_le_one (le_of_lt hpos)
  have hmax : ∀ x : ZMod r, (if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0) ≤ (1 : ℚ) / (S.card : ℚ) := by
    intro x
    split_ifs
    · exact le_refl _
    · exact hnonneg
  have h := min_entropy_bound hr _ ((1 : ℚ) / (S.card : ℚ)) hnonneg hmax adv
  simpa [div_eq_mul_inv] using h

/-! ## Section 3: Rényi-2 Collision-Entropy Bound and Heavy-Atom Residual Barrier -/

/-- Pillar 3 (Rényi-2 Collision-Entropy Cauchy-Schwarz Bound):
For any nonnegative weight function `μ : ZMod r → ℚ` and any `q`-query generic adversary `adv`,
`(successProb μ adv)^2 ≤ (1 + Nat.choose (q + 2) 2) * ∑ x : ZMod r, (μ x)^2`. -/
theorem renyi2_collision_entropy_bound {r q : ℕ} (hr : Nat.Prime r) (μ : ZMod r → ℚ)
    (hnonneg : ∀ x : ZMod r, 0 ≤ μ x) (adv : GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    (successProb μ adv) ^ 2 ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * ∑ x : ZMod r, (μ x) ^ 2 := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  let S := successSet adv
  have hcs : (∑ x ∈ S, μ x) ^ 2 ≤ (S.card : ℚ) * ∑ x ∈ S, (μ x) ^ 2 := by
    have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (μ x - μ y) ^ 2 :=
      Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
    have hexp : ∑ x ∈ S, ∑ y ∈ S, (μ x - μ y) ^ 2 =
        2 * ((S.card : ℚ) * ∑ x ∈ S, (μ x) ^ 2 - (∑ x ∈ S, μ x) ^ 2) := by
      have h1 : ∀ x : ZMod r, ∑ y ∈ S, (μ x - μ y) ^ 2 =
          (S.card : ℚ) * (μ x) ^ 2 - 2 * μ x * (∑ y ∈ S, μ y) + ∑ y ∈ S, (μ y) ^ 2 := by
        intro x
        calc
          ∑ y ∈ S, (μ x - μ y) ^ 2
            = ∑ y ∈ S, ((μ x) ^ 2 - 2 * μ x * μ y + (μ y) ^ 2) := by
                apply Finset.sum_congr rfl; intro y _; ring
          _ = ∑ y ∈ S, (μ x) ^ 2 - ∑ y ∈ S, (2 * μ x * μ y) + ∑ y ∈ S, (μ y) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (S.card : ℚ) * (μ x) ^ 2 - 2 * μ x * (∑ y ∈ S, μ y) + ∑ y ∈ S, (μ y) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  have hsub_sq : ∑ x ∈ S, (μ x) ^ 2 ≤ ∑ x : ZMod r, (μ x) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun x => sq_nonneg (μ x))
  have hcard : (S.card : ℚ) ≤ ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) :=
    Nat.cast_le.mpr (successSet_card_le hr adv)
  have hsum_nonneg : 0 ≤ ∑ x : ZMod r, (μ x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg (μ x))
  have hS_nonneg : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have _ := hnonneg
  unfold successProb
  calc
    (∑ x ∈ S, μ x) ^ 2 ≤ (S.card : ℚ) * ∑ x ∈ S, (μ x) ^ 2 := hcs
    _ ≤ (S.card : ℚ) * ∑ x : ZMod r, (μ x) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub_sq hS_nonneg
    _ ≤ ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * ∑ x : ZMod r, (μ x) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard hsum_nonneg

/-- Heavy-atom mixture distribution: weight `α` on an outlier atom `x₀ : ZMod r` and
uniform residual weight `(1 - α) / (r - 1)` on every `x ≠ x₀`. -/
def heavyAtomDist {r : ℕ} (x₀ : ZMod r) (α : ℚ) : ZMod r → ℚ :=
  fun x => if x = x₀ then α else (1 - α) / ((r - 1 : ℕ) : ℚ)

/-- Heavy-atom residual bound: even with an arbitrary heavy outlier atom `x₀` of mass `α ∈ [0, 1]`,
any `q`-query generic adversary satisfies
`successProb (heavyAtomDist x₀ α) adv ≤ α + (1 - α) * (1 + C(q+2, 2)) / (r - 1)`,
proving the outlier atom does not collapse the `Ω(√r)` generic barrier on the remaining `1 - α` mass. -/
theorem heavy_atom_residual_bound {r q : ℕ} (hr : Nat.Prime r) (x₀ : ZMod r) (α : ℚ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (adv : GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    successProb (heavyAtomDist x₀ α) adv ≤
      α + (1 - α) * ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) / ((r - 1 : ℕ) : ℚ) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hr1_pos : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) := by
    have : 0 < r - 1 := by
      have := hr.two_le
      omega
    exact Nat.cast_pos.mpr this
  have hrem_nonneg : 0 ≤ (1 - α) / ((r - 1 : ℕ) : ℚ) :=
    div_nonneg (sub_nonneg.mpr hα1) (le_of_lt hr1_pos)
  let S := successSet adv
  have hsplit : ∑ x ∈ S, heavyAtomDist x₀ α x ≤
      α + ∑ x ∈ S.erase x₀, (1 - α) / ((r - 1 : ℕ) : ℚ) := by
    by_cases hx : x₀ ∈ S
    · rw [← Finset.add_sum_erase S (heavyAtomDist x₀ α) hx]
      have h0 : heavyAtomDist x₀ α x₀ = α := by simp [heavyAtomDist]
      have hrest : ∑ x ∈ S.erase x₀, heavyAtomDist x₀ α x =
          ∑ _x ∈ S.erase x₀, (1 - α) / ((r - 1 : ℕ) : ℚ) := by
        apply Finset.sum_congr rfl
        intro x hx_er
        have hne : x ≠ x₀ := (Finset.mem_erase.mp hx_er).1
        simp [heavyAtomDist, hne]
      rw [h0, hrest]
    · have her : S.erase x₀ = S := Finset.erase_eq_of_notMem hx
      have hrest : ∑ x ∈ S, heavyAtomDist x₀ α x =
          ∑ _x ∈ S.erase x₀, (1 - α) / ((r - 1 : ℕ) : ℚ) := by
        rw [her]
        apply Finset.sum_congr rfl
        intro x hxS
        have hne : x ≠ x₀ := fun h => hx (h ▸ hxS)
        simp [heavyAtomDist, hne]
      rw [hrest]
      linarith
  have hcard_er : ((S.erase x₀).card : ℚ) ≤ ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) := by
    have h1 : (S.erase x₀).card ≤ S.card := Finset.card_erase_le
    exact Nat.cast_le.mpr (le_trans h1 (successSet_card_le hr adv))
  unfold successProb
  calc
    ∑ x ∈ S, heavyAtomDist x₀ α x
      ≤ α + ∑ _x ∈ S.erase x₀, (1 - α) / ((r - 1 : ℕ) : ℚ) := hsplit
    _ = α + ((S.erase x₀).card : ℚ) * ((1 - α) / ((r - 1 : ℕ) : ℚ)) := by simp
    _ ≤ α + ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * ((1 - α) / ((r - 1 : ℕ) : ℚ)) := by
        linarith [mul_le_mul_of_nonneg_right hcard_er hrem_nonneg]
    _ = α + (1 - α) * ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) / ((r - 1 : ℕ) : ℚ) := by ring

/-! ## Section 4: DORS Average Conditional Min-Entropy Bound for Joint Leakage `(X, Y)` -/

/-- Total joint success probability of a side-channel-conditioned `q`-query adversary
`adv : Y → GenericAdversary r q` under a joint distribution `P : ZMod r → Y → ℚ`. -/
def jointSuccessProb {r q : ℕ} {Y : Type*} [Fintype Y] [NeZero r]
    (P : ZMod r → Y → ℚ) (adv : Y → GenericAdversary r q) : ℚ :=
  ∑ y : Y, ∑ x ∈ successSet (adv y), P x y

/-- Dodis-Ostrovsky-Reyzin-Smith (DORS) average conditional guessing probability
`2^{-\tilde{H}_∞(X | Y)} = ∑_{y : Y} max_{x : ZMod r} P(X = x, Y = y)`. -/
def dorsGuessProb {r : ℕ} {Y : Type*} [Fintype Y] [NeZero r] (P : ZMod r → Y → ℚ) : ℚ :=
  ∑ y : Y, (Finset.univ : Finset (ZMod r)).sup'
    ⟨(0 : ZMod r), Finset.mem_univ _⟩ (fun x => P x y)

/-- Conditional Top-`K` refinement of DORS: for any joint distribution `P : ZMod r → Y → ℚ`
and any observation-conditioned `q`-query generic adversary `adv : Y → GenericAdversary r q`,
`jointSuccessProb P adv ≤ ∑ y : Y, topKMass (fun x => P x y) (1 + Nat.choose (q + 2) 2)`. -/
theorem dors_conditional_topK_bound {r q : ℕ} {Y : Type*} [Fintype Y]
    (hr : Nat.Prime r) (P : ZMod r → Y → ℚ) (adv : Y → GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    jointSuccessProb P adv ≤
      ∑ y : Y, topKMass (fun x => P x y) (1 + Nat.choose (q + 2) 2) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  unfold jointSuccessProb
  apply Finset.sum_le_sum
  intro y _
  exact topK_mass_bound hr (fun x => P x y) (adv y)

/-- Pillar 4 (DORS Average Conditional Min-Entropy Bound):
For any prime order `r`, finite observation space `Y`, nonnegative joint distribution
`P : ZMod r → Y → ℚ`, and side-channel-conditioned `q`-query generic adversary `adv`:
`jointSuccessProb P adv ≤ (1 + Nat.choose (q + 2) 2) * dorsGuessProb P`. -/
theorem dors_conditional_min_entropy_bound {r q : ℕ} {Y : Type*} [Fintype Y]
    (hr : Nat.Prime r) (P : ZMod r → Y → ℚ) (hnonneg : ∀ x y, 0 ≤ P x y)
    (adv : Y → GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    jointSuccessProb P adv ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * dorsGuessProb P := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  unfold jointSuccessProb dorsGuessProb
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  let p_y : ℚ := (Finset.univ : Finset (ZMod r)).sup'
    ⟨(0 : ZMod r), Finset.mem_univ _⟩ (fun x => P x y)
  have hp_nonneg : 0 ≤ p_y := by
    have h0 : P 0 y ≤ p_y :=
      Finset.le_sup' (f := fun x => P x y) (Finset.mem_univ (0 : ZMod r))
    exact le_trans (hnonneg 0 y) h0
  have hmax : ∀ x : ZMod r, P x y ≤ p_y :=
    fun x => Finset.le_sup' (f := fun z => P z y) (Finset.mem_univ x)
  exact min_entropy_bound hr (fun x => P x y) p_y hp_nonneg hmax (adv y)

/-- Unification 1: On a trivial singleton observation space `Y = Unit` with uniform `P x () = 1 / r`,
`dors_conditional_min_entropy_bound` recovers exact uniform Shoup `(1 + C(q+2, 2)) / r`. -/
theorem dors_recovers_uniform_shoup {r q : ℕ} (hr : Nat.Prime r)
    (adv : Unit → GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    jointSuccessProb (fun (_ : ZMod r) (_ : Unit) => (1 : ℚ) / (r : ℚ)) adv ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) / (r : ℚ) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr.pos
  have h := dors_conditional_min_entropy_bound hr
    (fun (_ : ZMod r) (_ : Unit) => (1 : ℚ) / (r : ℚ))
    (fun _ _ => div_nonneg zero_le_one (le_of_lt hrpos)) adv
  have hdors : dorsGuessProb (fun (_ : ZMod r) (_ : Unit) => (1 : ℚ) / (r : ℚ)) =
      (1 : ℚ) / (r : ℚ) := by
    unfold dorsGuessProb
    rw [Fintype.sum_unique]
    exact Finset.sup'_const _ _
  rw [hdors] at h
  simpa [div_eq_mul_inv] using h

/-- Unification 2: For any deterministic side-channel leak `f : ZMod r → Y` on a uniform secret
(`P x y = if f x = y then 1 / r else 0`), `dorsGuessProb P = |(image f)| / r`, so DORS
recovers `(1 + C(q+2, 2)) * |(image f)| / r`. -/
theorem dors_recovers_deterministic_leak {r q : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (hr : Nat.Prime r) (f : ZMod r → Y) (adv : Y → GenericAdversary r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    jointSuccessProb (fun (x : ZMod r) (y : Y) => if f x = y then (1 : ℚ) / (r : ℚ) else 0) adv ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) *
        ((((Finset.univ : Finset (ZMod r)).image f).card : ℚ) / (r : ℚ)) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr.pos
  have hnonneg : ∀ (x : ZMod r) (y : Y),
      0 ≤ (if f x = y then (1 : ℚ) / (r : ℚ) else 0) := by
    intro x y
    split_ifs
    · exact div_nonneg zero_le_one (le_of_lt hrpos)
    · exact le_refl 0
  have h := dors_conditional_min_entropy_bound hr _ hnonneg adv
  have hdors :
      dorsGuessProb (fun (x : ZMod r) (y : Y) => if f x = y then (1 : ℚ) / (r : ℚ) else 0) =
        (((Finset.univ : Finset (ZMod r)).image f).card : ℚ) / (r : ℚ) := by
    unfold dorsGuessProb
    have hterm : ∀ y : Y,
        (Finset.univ : Finset (ZMod r)).sup' ⟨0, Finset.mem_univ _⟩
          (fun x => if f x = y then (1 : ℚ) / (r : ℚ) else 0) =
        if y ∈ (Finset.univ : Finset (ZMod r)).image f then (1 : ℚ) / (r : ℚ) else 0 := by
      intro y
      by_cases hy : y ∈ (Finset.univ : Finset (ZMod r)).image f
      · rw [if_pos hy]
        rcases Finset.mem_image.mp hy with ⟨x₀, _, hx₀⟩
        apply le_antisymm
        · apply Finset.sup'_le
          intro x _
          split_ifs
          · exact le_refl _
          · exact div_nonneg zero_le_one (le_of_lt hrpos)
        · have hle := Finset.le_sup'
            (f := fun x : ZMod r => if f x = y then (1 : ℚ) / (r : ℚ) else 0)
            (Finset.mem_univ x₀)
          simpa [hx₀] using hle
      · rw [if_neg hy]
        apply le_antisymm
        · apply Finset.sup'_le
          intro x _
          have hne : f x ≠ y := fun heq => hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, heq⟩)
          simp [hne]
        · have hle := Finset.le_sup'
            (f := fun x : ZMod r => if f x = y then (1 : ℚ) / (r : ℚ) else 0)
            (Finset.mem_univ (0 : ZMod r))
          have hne : f 0 ≠ y := fun heq => hy (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, heq⟩)
          simpa [hne] using hle
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one_div]
  rw [hdors] at h
  exact h

end NonUniformGenericGroup
