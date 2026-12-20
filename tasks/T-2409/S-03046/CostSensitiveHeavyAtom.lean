import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Finite Generic-Group Bound for Shared-Secret Multi-Group ECDLP

This standalone Lean 4 file formalizes the finite generic-group model for
shared-secret multi-group ECDLP:
- `M` cyclic groups of prime orders `r : Fin M → ℕ` (with `∀ i, Nat.Prime (r i)`),
- a shared secret `n ∈ Fin N` (`N > 0`) defining targets `Q_i = [n]P_i` in each group,
- a total query budget `T` split across groups as `q : Fin M → ℕ` with `∑ i, q i ≤ T`.

Main machine-checked theorems:
1. `linear_collision_roots_card_le_one`: Over a prime order `p`, any nontrivial
   affine-linear relation `(a₁ - a₂) + (b₁ - b₂) * X ≡ 0 (mod p)` has at most 1 root in `ZMod p`.
2. `single_group_bad_residues_card_le`: With `q_i` group operations starting from `(P_i, Q_i)`
   (`q_i + 2` affine-linear forms), the set of colliding residues `B_i ⊆ ZMod (r i)` has
   cardinality at most `Nat.choose (q_i + 2) 2`.
3. `mod_preimage_card_le_ceil`: For any residue `c : ZMod r` (`r > 0`), the preimage
   `{n : Fin N | (n : ZMod r) = c}` has cardinality at most `(N + r - 1) / r`, and equals
   `N / r` whenever `r ∣ N`.
4. `multi_group_success_count_bound` & `multi_group_success_prob_bound`: Any deterministic
   generic-group adversary that produces a fixed guess on collision-free transcripts succeeds on
   at most `1 + ∑ i, Nat.choose (q i + 2) 2 * ((N + r i - 1) / r i)` secrets out of `N`.
5. `multi_group_success_prob_bound_dvd`: When `∀ i, r i ∣ N` (e.g., `N = ∏ i, r i`),
   success probability is at most `1 / N + ∑ i, (Nat.choose (q i + 2) 2 : ℚ) / (r i : ℚ)`.
6. `sum_choose_budget_le` & `multi_group_total_budget_bound`: For `∑ i, q i ≤ T` and
   `r_min ≤ r i`, `∑ i, Nat.choose (q i + 2) 2 ≤ Nat.choose (T + 2) 2 + (M - 1)`,
   ruling out generic-group speedups below `Ω(√r_min)`.
7. `single_group_limit_M1`: Instantiating `M = 1`, `N = r 0`, `q 0 = T` recovers the exact
   standard Shoup single-group finite bound `(1 + Nat.choose (T + 2) 2) / r 0`.
8. `crt_recovery_uniqueness`: For any subset `S : Finset (Fin M)` of pairwise distinct prime
   orders with `N ≤ ∏ i ∈ S, r i` (and corollary when `N < ∏ i ∈ S, r i`), the residues
   `(n mod r i)_{i ∈ S}` uniquely determine `n ∈ Fin N`.
9. `observation_equivalence_class_bound`: For any observation map `f : Fin N → α` and
   guessing function `g : α → Fin N`, at most `(Finset.univ.image f).card` secrets are
   recovered, matching exact equivalence-class counting.
-/

namespace SharedSecretMultiGroup

open Finset BigOperators

/-- Specification of an `M`-group shared-secret ECDLP instance with prime orders `r i`,
shared secret space `Fin N`, query allocation `q i`, and total budget `T`. -/
structure MultiGroupInstance (M : ℕ) where
  N : ℕ
  hN : 0 < N
  r : Fin M → ℕ
  hr_prime : ∀ i, Nat.Prime (r i)
  q : Fin M → ℕ
  T : ℕ
  hbudget : ∑ i : Fin M, q i ≤ T

/-- An affine-linear group element `a + b * X` in `ZMod p` produced by a generic-group
algorithm given `(P, Q = [X]P)`. -/
structure LinearForm (p : ℕ) where
  a : ZMod p
  b : ZMod p
deriving DecidableEq

/-- Evaluation of a linear form `a + b * X` at secret residue `x : ZMod p`. -/
def LinearForm.eval {p : ℕ} (L : LinearForm p) (x : ZMod p) : ZMod p :=
  L.a + L.b * x

/-- A nontrivial collision occurs between `L₁` and `L₂` at `x` when `L₁ ≠ L₂` and
`L₁.eval x = L₂.eval x`. -/
def NontrivialCollision {p : ℕ} (L₁ L₂ : LinearForm p) (x : ZMod p) : Prop :=
  L₁ ≠ L₂ ∧ L₁.eval x = L₂.eval x

instance {p : ℕ} [NeZero p] (L₁ L₂ : LinearForm p) (x : ZMod p) :
    Decidable (NontrivialCollision L₁ L₂ x) :=
  inferInstanceAs (Decidable (L₁ ≠ L₂ ∧ L₁.eval x = L₂.eval x))

/-- Over a prime order `p`, any two distinct linear forms agree on at most one residue in `ZMod p`. -/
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
    have h1 : (L₁.a - L₂.a) + (L₁.b - L₂.b) * x = 0 := by
      linear_combination hx_eq
    have h2 : (L₁.a - L₂.a) + (L₁.b - L₂.b) * y = 0 := by
      linear_combination hy_eq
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

/-- Set of unordered index pairs `(j, k)` with `j < k` in `Fin m`. -/
def strictPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)

/-- The number of strict pairs `(j, k)` with `j < k` in `Fin m` is `Nat.choose m 2`. -/
theorem card_strictPairs (m : ℕ) : (strictPairs m).card = Nat.choose m 2 := by
  induction m with
  | zero =>
    simp [strictPairs]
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
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hab'
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact j.isLt
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    rw [hcard, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- A generic-group transcript in a single group of prime order `p` making `q` group
operations yields `q + 2` affine-linear forms (initial `(P, Q)` plus `q` derived elements). -/
abbrev GroupTranscript (p q : ℕ) := Fin (q + 2) → LinearForm p

/-- The set of residues `x : ZMod p` that trigger at least one nontrivial collision among
the `q + 2` linear forms of a transcript `tr`. -/
def badResidues {p q : ℕ} [NeZero p] (tr : GroupTranscript p q) : Finset (ZMod p) :=
  (strictPairs (q + 2)).biUnion (fun idx =>
    Finset.univ.filter (fun x : ZMod p => NontrivialCollision (tr idx.1) (tr idx.2) x))

/-- Shoup-style single-group collision bound: for any transcript with `q` queries over a
prime-order group `ZMod p`, at most `Nat.choose (q + 2) 2` residues trigger a nontrivial collision. -/
theorem single_group_bad_residues_card_le {p q : ℕ} (hp : Nat.Prime p)
    (tr : GroupTranscript p q) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (badResidues tr).card ≤ Nat.choose (q + 2) 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  calc
    (badResidues tr).card
      ≤ ∑ idx ∈ strictPairs (q + 2),
          (Finset.univ.filter (fun x : ZMod p => NontrivialCollision (tr idx.1) (tr idx.2) x)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _idx ∈ strictPairs (q + 2), 1 := by
        apply Finset.sum_le_sum
        intro idx _
        exact linear_collision_roots_card_le_one hp (tr idx.1) (tr idx.2)
    _ = (strictPairs (q + 2)).card := by simp
    _ = Nat.choose (q + 2) 2 := card_strictPairs (q + 2)

/-- For any positive modulus `r` and target residue `c < r`, the number of `n : Fin N`
with `n % r = c` is at most `(N + r - 1) / r` (the ceiling `⌈N / r⌉`). -/
theorem mod_residue_preimage_card_le_ceil (N r c : ℕ) (hr : 0 < r) :
    (Finset.univ.filter (fun n : Fin N => n.val % r = c)).card ≤ (N + r - 1) / r := by
  let S := Finset.univ.filter (fun n : Fin N => n.val % r = c)
  let K := (N + r - 1) / r
  let f : Fin N → ℕ := fun n => n.val / r
  have hmaps : ∀ n ∈ S, f n ∈ Finset.range K := by
    intro n hn
    simp only [Finset.mem_range, K, f]
    have hlt : n.val < N := n.isLt
    have hle : n.val + 1 ≤ N := hlt
    have h1 : (n.val / r) * r ≤ n.val := Nat.div_mul_le_self n.val r
    have h2 : (n.val / r) * r + r ≤ N + r - 1 := by omega
    have h3 : (n.val / r + 1) * r ≤ N + r - 1 := by
      calc
        (n.val / r + 1) * r = (n.val / r) * r + r := by ring
        _ ≤ N + r - 1 := h2
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hr).2 h3)
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have ha_mod : a.val % r = c := (Finset.mem_filter.mp ha).2
    have hb_mod : b.val % r = c := (Finset.mem_filter.mp hb).2
    have hfa : a.val / r = b.val / r := hab
    have hdiv_a := Nat.div_add_mod a.val r
    have hdiv_b := Nat.div_add_mod b.val r
    ext
    rw [← hdiv_a, ← hdiv_b, hfa, ha_mod, hb_mod]
  calc
    S.card ≤ (Finset.range K).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = K := Finset.card_range K

/-- When `r ∣ N`, the ceiling `(N + r - 1) / r` equals the exact quotient `N / r`. -/
theorem ceil_div_eq_div_of_dvd {N r : ℕ} (hr : 0 < r) (hdvd : r ∣ N) :
    (N + r - 1) / r = N / r := by
  rcases hdvd with ⟨k, rfl⟩
  cases k with
  | zero =>
    simp only [mul_zero, zero_add, Nat.zero_div]
    exact Nat.div_eq_of_lt (by omega)
  | succ m =>
    have h1 : r * (m + 1) + r - 1 = r * (m + 1) + (r - 1) := by omega
    rw [h1, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_div_right _ hr]

/-- The set of shared secrets `n : Fin N` whose residue `n mod r` lies in a set `B : Finset (ZMod r)`. -/
def preimageMod (N r : ℕ) [NeZero r] (B : Finset (ZMod r)) : Finset (Fin N) :=
  Finset.univ.filter (fun n : Fin N => ((n.val : ZMod r) ∈ B))

/-- Finite preimage bound: lifting a residue set `B ⊆ ZMod r` into `Fin N` produces at most
`B.card * ((N + r - 1) / r)` secrets. -/
theorem preimageMod_card_le (N r : ℕ) (hr : 0 < r) (B : Finset (ZMod r)) :
    haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
    (preimageMod N r B).card ≤ B.card * ((N + r - 1) / r) := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hsub : preimageMod N r B ⊆
      B.biUnion (fun c => Finset.univ.filter (fun n : Fin N => n.val % r = c.val)) := by
    intro n hn
    simp only [preimageMod, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(n.val : ZMod r), hn, ?_⟩
    rw [ZMod.val_natCast]
  calc
    (preimageMod N r B).card
      ≤ (B.biUnion (fun c => Finset.univ.filter (fun n : Fin N => n.val % r = c.val))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ B, (Finset.univ.filter (fun n : Fin N => n.val % r = c.val)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ B, ((N + r - 1) / r) := by
        apply Finset.sum_le_sum
        intro c _
        exact mod_residue_preimage_card_le_ceil N r c.val hr
    _ = B.card * ((N + r - 1) / r) := by simp

/-- A multi-group generic-group adversary transcript consists of one transcript per group
together with a default guess `defaultGuess : Fin N` returned whenever no nontrivial
collision occurs in any group. -/
structure MultiGroupAdversary {M : ℕ} (inst : MultiGroupInstance M) where
  transcript : ∀ i : Fin M, GroupTranscript (inst.r i) (inst.q i)
  defaultGuess : Fin inst.N

/-- The set of secrets `n : Fin inst.N` on which a multi-group adversary can succeed:
either `n` triggers a nontrivial collision in some group `i`, or `n` equals the adversary's
collision-free `defaultGuess`. -/
def successSecrets {M : ℕ} {inst : MultiGroupInstance M}
    (adv : MultiGroupAdversary inst) : Finset (Fin inst.N) :=
  {adv.defaultGuess} ∪
    Finset.univ.biUnion (fun i : Fin M =>
      haveI : NeZero (inst.r i) := ⟨(inst.hr_prime i).ne_zero⟩
      preimageMod inst.N (inst.r i) (badResidues (adv.transcript i)))

/-- Main finite counting bound for shared-secret `M`-group generic-group ECDLP:
for any query split `q_1 + ... + q_M ≤ T`, the number of secrets `n ∈ Fin N` on which
the adversary succeeds is at most `1 + ∑ i, Nat.choose (q i + 2) 2 * ⌈N / r i⌉`. -/
theorem multi_group_success_count_bound {M : ℕ} (inst : MultiGroupInstance M)
    (adv : MultiGroupAdversary inst) :
    (successSecrets adv).card ≤
      1 + ∑ i : Fin M, Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) := by
  unfold successSecrets
  calc
    ({adv.defaultGuess} ∪
      Finset.univ.biUnion (fun i : Fin M =>
        haveI : NeZero (inst.r i) := ⟨(inst.hr_prime i).ne_zero⟩
        preimageMod inst.N (inst.r i) (badResidues (adv.transcript i)))).card
      ≤ ({adv.defaultGuess} : Finset (Fin inst.N)).card +
        (Finset.univ.biUnion (fun i : Fin M =>
          haveI : NeZero (inst.r i) := ⟨(inst.hr_prime i).ne_zero⟩
          preimageMod inst.N (inst.r i) (badResidues (adv.transcript i)))).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + ∑ i : Fin M,
        (haveI : NeZero (inst.r i) := ⟨(inst.hr_prime i).ne_zero⟩
         (preimageMod inst.N (inst.r i) (badResidues (adv.transcript i))).card) := by
        simp only [Finset.card_singleton]
        exact Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ i : Fin M,
        Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) := by
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro i _
        have hpos : 0 < inst.r i := (inst.hr_prime i).pos
        haveI : NeZero (inst.r i) := ⟨(inst.hr_prime i).ne_zero⟩
        calc
          (preimageMod inst.N (inst.r i) (badResidues (adv.transcript i))).card
            ≤ (badResidues (adv.transcript i)).card * ((inst.N + inst.r i - 1) / inst.r i) :=
              preimageMod_card_le inst.N (inst.r i) hpos (badResidues (adv.transcript i))
          _ ≤ Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) :=
              Nat.mul_le_mul_right _ (single_group_bad_residues_card_le (inst.hr_prime i) (adv.transcript i))

/-- Rational probability form of the main finite multi-group generic-group ECDLP bound. -/
theorem multi_group_success_prob_bound {M : ℕ} (inst : MultiGroupInstance M)
    (adv : MultiGroupAdversary inst) :
    ((successSecrets adv).card : ℚ) / (inst.N : ℚ) ≤
      (1 : ℚ) / (inst.N : ℚ) +
        ∑ i : Fin M,
          ((Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) : ℕ) : ℚ) /
            (inst.N : ℚ) := by
  have hNpos : (0 : ℚ) < (inst.N : ℚ) := Nat.cast_pos.mpr inst.hN
  have hcnt := multi_group_success_count_bound inst adv
  have hq : ((successSecrets adv).card : ℚ) ≤
      (1 : ℚ) + ∑ i : Fin M,
        ((Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) : ℕ) : ℚ) := by
    exact_mod_cast hcnt
  calc
    ((successSecrets adv).card : ℚ) / (inst.N : ℚ)
      ≤ ((1 : ℚ) + ∑ i : Fin M,
          ((Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) : ℕ) : ℚ)) /
          (inst.N : ℚ) := div_le_div_of_nonneg_right hq (le_of_lt hNpos)
    _ = (1 : ℚ) / (inst.N : ℚ) +
          (∑ i : Fin M,
            ((Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) : ℕ) : ℚ)) /
          (inst.N : ℚ) := add_div _ _ _
    _ = (1 : ℚ) / (inst.N : ℚ) +
          ∑ i : Fin M,
            ((Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) : ℕ) : ℚ) /
              (inst.N : ℚ) := by
        rw [Finset.sum_div]

/-- Divisible-domain corollary: when `∀ i, r i ∣ N` (for example `N = ∏ i, r i`),
the ceiling disappears and the finite success probability bound simplifies cleanly to
`1 / N + ∑ i, C(q_i + 2, 2) / r_i`. -/
theorem multi_group_success_prob_bound_dvd {M : ℕ} (inst : MultiGroupInstance M)
    (adv : MultiGroupAdversary inst) (hdvd : ∀ i : Fin M, inst.r i ∣ inst.N) :
    ((successSecrets adv).card : ℚ) / (inst.N : ℚ) ≤
      (1 : ℚ) / (inst.N : ℚ) +
        ∑ i : Fin M, (Nat.choose (inst.q i + 2) 2 : ℚ) / (inst.r i : ℚ) := by
  have hmain := multi_group_success_prob_bound inst adv
  have hsum_eq :
      ∑ i : Fin M,
        ((Nat.choose (inst.q i + 2) 2 * ((inst.N + inst.r i - 1) / inst.r i) : ℕ) : ℚ) /
          (inst.N : ℚ) =
      ∑ i : Fin M, (Nat.choose (inst.q i + 2) 2 : ℚ) / (inst.r i : ℚ) := by
    apply Finset.sum_congr rfl
    intro i _
    have hrpos : 0 < inst.r i := (inst.hr_prime i).pos
    have hceil := ceil_div_eq_div_of_dvd hrpos (hdvd i)
    rw [hceil]
    rcases hdvd i with ⟨k, hk⟩
    have hNne : (inst.N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt inst.hN)
    have hrne : (inst.r i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrpos)
    have hk_div : inst.N / inst.r i = k := by
      rw [hk, Nat.mul_div_right _ hrpos]
    rw [hk_div, Nat.cast_mul, hk, Nat.cast_mul]
    have hkne : (k : ℚ) ≠ 0 := by
      intro hk0
      have : inst.N = 0 := by
        rw [hk]
        have : k = 0 := Nat.cast_eq_zero.mp hk0
        simp [this]
      exact Nat.ne_of_gt inst.hN this
    field_simp [hrne, hkne]
  rw [hsum_eq] at hmain
  exact hmain

/-- Superadditivity of shifted triangular numbers `C(a + 2, 2)`:
`C(a + 2, 2) + C(b + 2, 2) ≤ C(a + b + 2, 2) + 1`. -/
lemma choose_add_two_superadd (a b : ℕ) :
    Nat.choose (a + 2) 2 + Nat.choose (b + 2) 2 ≤ Nat.choose (a + b + 2) 2 + 1 := by
  have hform : ∀ n : ℕ, 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
    intro n
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    have h := Nat.mul_div_cancel' hdiv
    simpa [Nat.add_sub_cancel] using h
  have h1 := hform a
  have h2 := hform b
  have h3 := hform (a + b)
  nlinarith

/-- Total-budget aggregation lemma: for any non-empty finite set `S` of groups with
`∑ i ∈ S, q i ≤ T`, the sum of per-group collision counts satisfies
`∑ i ∈ S, C(q i + 2, 2) ≤ C(T + 2, 2) + (S.card - 1)`. -/
theorem sum_choose_budget_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (q : ι → ℕ)
    (hS : S.Nonempty) :
    ∑ i ∈ S, Nat.choose (q i + 2) 2 ≤ Nat.choose ((∑ i ∈ S, q i) + 2) 2 + (S.card - 1) := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hih := ih hs
      have hsup := choose_add_two_superadd (q a) (∑ i ∈ s, q i)
      have hscard : 1 ≤ s.card := Finset.Nonempty.card_pos hs
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- Total-budget worst-case bound when `M ≥ 1`, `∀ i, r i ∣ N`, and `r_min ≤ r i`:
no allocation of `T` queries across `M` groups can exceed
`1 / N + (C(T + 2, 2) + (M - 1)) / r_min`, ruling out any `o(√r_min)` generic speedup. -/
theorem multi_group_total_budget_bound {M : ℕ} (hM : 0 < M) (inst : MultiGroupInstance M)
    (adv : MultiGroupAdversary inst) (r_min : ℕ) (hr_min_pos : 0 < r_min)
    (hr_min : ∀ i : Fin M, r_min ≤ inst.r i)
    (hdvd : ∀ i : Fin M, inst.r i ∣ inst.N) :
    ((successSecrets adv).card : ℚ) / (inst.N : ℚ) ≤
      (1 : ℚ) / (inst.N : ℚ) +
        ((Nat.choose (inst.T + 2) 2 + (M - 1) : ℕ) : ℚ) / (r_min : ℚ) := by
  have h1 := multi_group_success_prob_bound_dvd inst adv hdvd
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := by
    exact ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hsum_nat : ∑ i : Fin M, Nat.choose (inst.q i + 2) 2 ≤
      Nat.choose (inst.T + 2) 2 + (M - 1) := by
    have hstep := sum_choose_budget_le (Finset.univ : Finset (Fin M)) inst.q hne
    rw [Finset.card_univ, Fintype.card_fin] at hstep
    have hmono : Nat.choose ((∑ i : Fin M, inst.q i) + 2) 2 ≤ Nat.choose (inst.T + 2) 2 :=
      Nat.choose_le_choose 2 (Nat.add_le_add_right inst.hbudget 2)
    omega
  have hrmin_qpos : (0 : ℚ) < (r_min : ℚ) := Nat.cast_pos.mpr hr_min_pos
  have h2 : ∑ i : Fin M, (Nat.choose (inst.q i + 2) 2 : ℚ) / (inst.r i : ℚ) ≤
      ∑ i : Fin M, (Nat.choose (inst.q i + 2) 2 : ℚ) / (r_min : ℚ) := by
    apply Finset.sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hrmin_qpos (Nat.cast_le.mpr (hr_min i))
  have h3 : ∑ i : Fin M, (Nat.choose (inst.q i + 2) 2 : ℚ) / (r_min : ℚ) ≤
      ((Nat.choose (inst.T + 2) 2 + (M - 1) : ℕ) : ℚ) / (r_min : ℚ) := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hrmin_qpos)
    exact_mod_cast hsum_nat
  linarith

/-- Exact single-group limit (`M = 1`, `N = r 0`, `q 0 = T`): recovers the classic Shoup
single-group generic-group bound `(1 + C(T + 2, 2)) / r 0`. -/
theorem single_group_limit_M1 (inst : MultiGroupInstance 1)
    (adv : MultiGroupAdversary inst)
    (hN_eq : inst.N = inst.r 0) (hq_eq : inst.q 0 = inst.T) :
    ((successSecrets adv).card : ℚ) / (inst.r 0 : ℚ) ≤
      ((1 + Nat.choose (inst.T + 2) 2 : ℕ) : ℚ) / (inst.r 0 : ℚ) := by
  have hdvd : ∀ i : Fin 1, inst.r i ∣ inst.N := by
    intro i
    fin_cases i
    exact hN_eq ▸ dvd_refl (inst.r 0)
  have h := multi_group_success_prob_bound_dvd inst adv hdvd
  rw [Fin.sum_univ_one, hq_eq] at h
  have hN_q : (inst.N : ℚ) = (inst.r 0 : ℚ) := by exact_mod_cast hN_eq
  rw [hN_q] at h
  have hcomb : (1 : ℚ) / (inst.r 0 : ℚ) + (Nat.choose (inst.T + 2) 2 : ℚ) / (inst.r 0 : ℚ) =
      ((1 + Nat.choose (inst.T + 2) 2 : ℕ) : ℚ) / (inst.r 0 : ℚ) := by
    push_cast
    rw [add_div]
  linarith

/-- Product of pairwise coprime divisors divides an integer whenever each individual factor divides it. -/
lemma prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (r : ι → ℕ) (d : ℕ)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (r i) (r j))
    (hdvd : ∀ i ∈ S, r i ∣ d) :
    (∏ i ∈ S, r i) ∣ d := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (r i) (r j) := by
      intro i hi j hj hij
      exact hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hdvd_s : ∀ i ∈ s, r i ∣ d := by
      intro i hi
      exact hdvd i (Finset.mem_insert_of_mem hi)
    have hprod_dvd : (∏ i ∈ s, r i) ∣ d := ih hcop_s hdvd_s
    have ha_dvd : r a ∣ d := hdvd a (Finset.mem_insert_self a s)
    have hcop_prod : Nat.Coprime (r a) (∏ i ∈ s, r i) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact hcop a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd ha_dvd hprod_dvd

/-- CRT recovery uniqueness theorem: if `S` is a subset of queried groups with pairwise
distinct prime orders whose product satisfies `N ≤ ∏ i ∈ S, r i`, then the residues
`n mod r i` (`i ∈ S`) uniquely determine any secret `n ∈ Fin N`. -/
theorem crt_recovery_uniqueness {M : ℕ} (inst : MultiGroupInstance M)
    (S : Finset (Fin M))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inst.r i ≠ inst.r j)
    (hprod : inst.N ≤ ∏ i ∈ S, inst.r i)
    (n₁ n₂ : Fin inst.N)
    (hmod : ∀ i ∈ S, n₁.val % inst.r i = n₂.val % inst.r i) :
    n₁ = n₂ := by
  have hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (inst.r i) (inst.r j) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (inst.hr_prime i) (inst.hr_prime j)).2 (hinj i hi j hj hij)
  have hle_case : ∀ a b : Fin inst.N, a.val ≤ b.val →
      (∀ i ∈ S, a.val % inst.r i = b.val % inst.r i) → a = b := by
    intro a b hab hmod_ab
    have hdvd_each : ∀ i ∈ S, inst.r i ∣ (b.val - a.val) := by
      intro i hi
      exact (Nat.modEq_iff_dvd' hab).1 (hmod_ab i hi)
    have hpdvd : (∏ i ∈ S, inst.r i) ∣ (b.val - a.val) :=
      prod_dvd_of_pairwise_coprime S inst.r (b.val - a.val) hcop hdvd_each
    have hdiff_lt : b.val - a.val < ∏ i ∈ S, inst.r i := by
      have hb : b.val < inst.N := b.isLt
      omega
    have hdiff_zero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hpdvd hdiff_lt
    ext
    omega
  rcases le_total n₁.val n₂.val with h | h
  · exact hle_case n₁ n₂ h hmod
  · exact (hle_case n₂ n₁ h (fun i hi => (hmod i hi).symm)).symm

/-- Strict-inequality CRT recovery corollary: whenever `∏ i ∈ S, r i > N`, the residues
`(n mod r i)_{i ∈ S}` uniquely determine `n ∈ Fin N`. -/
theorem crt_recovery_corollary_gt {M : ℕ} (inst : MultiGroupInstance M)
    (S : Finset (Fin M))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inst.r i ≠ inst.r j)
    (hprod : inst.N < ∏ i ∈ S, inst.r i)
    (n₁ n₂ : Fin inst.N)
    (hmod : ∀ i ∈ S, n₁.val % inst.r i = n₂.val % inst.r i) :
    n₁ = n₂ :=
  crt_recovery_uniqueness inst S hinj (le_of_lt hprod) n₁ n₂ hmod

/-- Equivalence-class optimality bound: for any observation map `f : Fin N → α` and any
deterministic guesser `g : α → Fin N`, the number of correctly recovered secrets is at most
the number of distinct observation equivalence classes `(Finset.univ.image f).card`. -/
theorem observation_equivalence_class_bound {N : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin N → α) (g : α → Fin N) :
    (Finset.univ.filter (fun n : Fin N => g (f n) = n)).card ≤
      (Finset.univ.image f).card := by
  let S := Finset.univ.filter (fun n : Fin N => g (f n) = n)
  have hmaps : ∀ n ∈ S, f n ∈ Finset.univ.image f := by
    intro n _
    exact Finset.mem_image_of_mem f (Finset.mem_univ n)
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    calc
      a = g (f a) := ha.symm
      _ = g (f b) := by rw [hab]
      _ = b := hb
  exact Finset.card_le_card_of_injOn f hmaps hinj


/-! ## R63: residual secret set after removing m known atoms -/
structure ResidualInstance (r : ℕ) where
  hp : Nat.Prime r
  m : ℕ
  hm : m < r
  q : ℕ

structure ResidualAdversary {r : ℕ} (inst : ResidualInstance r) where
  transcript : GroupTranscript r inst.q
  defaultGuess : Fin (r - inst.m)

def residualSuccess {r : ℕ} {inst : ResidualInstance r}
    (adv : ResidualAdversary inst) : Finset (Fin (r - inst.m)) :=
  {adv.defaultGuess} ∪
    (haveI : NeZero r := ⟨inst.hp.ne_zero⟩
     preimageMod (r - inst.m) r (badResidues adv.transcript))

lemma residual_ceil_eq_one {r m : ℕ} (hm : m < r) :
    (r - m + r - 1) / r = 1 := by
  have hpos : 0 < r - m := Nat.sub_pos_of_lt hm
  have hr : 0 < r := by omega
  rw [show r - m + r - 1 = (r - m - 1) + r by omega, Nat.add_div_right _ (by omega : 0 < r)]
  rw [Nat.div_eq_of_lt (by omega : r - m - 1 < r)]

/-- Exact finite Shoup count on the `r-m` non-atom secrets. -/
theorem residual_success_count_bound {r : ℕ} {inst : ResidualInstance r}
    (adv : ResidualAdversary inst) :
    (residualSuccess adv).card ≤ 1 + Nat.choose (inst.q + 2) 2 := by
  haveI : NeZero r := ⟨inst.hp.ne_zero⟩
  unfold residualSuccess
  calc
    ({adv.defaultGuess} ∪ preimageMod (r - inst.m) r (badResidues adv.transcript)).card
      ≤ ({adv.defaultGuess} : Finset (Fin (r - inst.m))).card +
          (preimageMod (r - inst.m) r (badResidues adv.transcript)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + (badResidues adv.transcript).card * ((r - inst.m + r - 1) / r) := by
        simp only [Finset.card_singleton]
        exact Nat.add_le_add_left
          (preimageMod_card_le (r - inst.m) r inst.hp.pos (badResidues adv.transcript)) 1
    _ ≤ 1 + Nat.choose (inst.q + 2) 2 * ((r - inst.m + r - 1) / r) := by
        exact Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (single_group_bad_residues_card_le inst.hp adv.transcript)) 1
    _ = 1 + Nat.choose (inst.q + 2) 2 := by rw [residual_ceil_eq_one inst.hm, mul_one]

/-- Rational residual success-probability bound `(1+C(q+2,2))/(r-m)`. -/
theorem residual_success_prob_bound {r : ℕ} {inst : ResidualInstance r}
    (adv : ResidualAdversary inst) :
    ((residualSuccess adv).card : ℚ) / ((r - inst.m : ℕ) : ℚ) ≤
      ((1 + Nat.choose (inst.q + 2) 2 : ℕ) : ℚ) / ((r - inst.m : ℕ) : ℚ) := by
  have hN : (0 : ℚ) < ((r - inst.m : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt inst.hm
  have hcount := residual_success_count_bound adv
  have hq : ((residualSuccess adv).card : ℚ) ≤ (1 + Nat.choose (inst.q + 2) 2 : ℕ) := by
    exact_mod_cast hcount
  exact div_le_div_of_nonneg_right hq (le_of_lt hN)

lemma choose_add_two_le_sq (q : ℕ) : 1 + Nat.choose (q + 2) 2 ≤ (q + 2) ^ 2 := by
  have hform : 2 * Nat.choose (q + 2) 2 = (q + 2) * (q + 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (q + 2) * (q + 1) := by
      rw [mul_comm]
      exact even_iff_two_dvd.mp (Nat.even_mul_succ_self (q + 1))
    exact Nat.mul_div_cancel_left' hdiv
  nlinarith [hform]

/-- If residual success is at least `delta`, then `delta*(r-m) <= (q+2)^2`. -/
theorem residual_query_lower_bound {r : ℕ} {inst : ResidualInstance r}
    (adv : ResidualAdversary inst) {δ : ℚ} (hδ : 0 ≤ δ)
    (hδsuccess : δ ≤ ((residualSuccess adv).card : ℚ) / ((r - inst.m : ℕ) : ℚ)) :
    δ * ((r - inst.m : ℕ) : ℚ) ≤ ((inst.q + 2 : ℕ) : ℚ) ^ 2 := by
  have hN : (0 : ℚ) < ((r - inst.m : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt inst.hm
  have hmain := le_trans hδsuccess (residual_success_prob_bound adv)
  have hmul := (le_div_iff₀ hN).mp hmain
  have hchoose : ((1 + Nat.choose (inst.q + 2) 2 : ℕ) : ℚ) ≤ ((inst.q + 2 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast choose_add_two_le_sq inst.q
  exact hmul.trans hchoose

/-- Explicit square-root residual query barrier. -/
theorem residual_sqrt_query_barrier {r : ℕ} {inst : ResidualInstance r}
    (adv : ResidualAdversary inst) {δ : ℚ} (hδ : 0 ≤ δ)
    (hδsuccess : δ ≤ ((residualSuccess adv).card : ℚ) / ((r - inst.m : ℕ) : ℚ)) :
    Real.sqrt (δ * ((r - inst.m : ℕ) : ℚ)) ≤ ((inst.q + 2 : ℕ) : ℚ) := by
  have hreal : (δ : ℝ) * ((r - inst.m : ℕ) : ℝ) ≤ ((inst.q + 2 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast residual_query_lower_bound adv hδ hδsuccess
  exact (Real.sqrt_le_left (by positivity)).mpr hreal

end SharedSecretMultiGroup

namespace CostSensitiveHeavyAtom

open Equiv Equiv.Perm Finset Function

/-- Disjoint atom-check cost: position `i+1` times the atom mass. -/
def atomCheckCost {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ((i.val : ℝ) + 1) * p i

/-- Exact disjoint residual mass: one secret can equal at most one atom. -/
def tailMass {m : ℕ} (p : Fin m → ℝ) : ℝ := 1 - ∑ i : Fin m, p i

/-- Exact expected work including every failed atom check. -/
def expectedWork {m : ℕ} (p : Fin m → ℝ) (C : ℝ) : ℝ :=
  atomCheckCost p + tailMass p * C

lemma tailMass_comp_perm {m : ℕ} (p : Fin m → ℝ) (σ : Perm (Fin m)) :
    tailMass (p ∘ σ) = tailMass p := by
  unfold tailMass
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ p]

lemma checkIndex_monotone {m : ℕ} : Monotone (fun i : Fin m => (i.val : ℝ) + 1) := by
  intro i j hij
  have hv : i.val ≤ j.val := hij
  exact add_le_add_left (by exact_mod_cast hv) 1

/-- Rearrangement: decreasing mass/cost ratio minimizes expected atom checks. -/
theorem atomCheckCost_le_of_antitone {m : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (σ : Perm (Fin m)) :
    atomCheckCost p ≤ atomCheckCost (p ∘ σ) := by
  have h := (checkIndex_monotone.antivary hp).sum_smul_le_sum_smul_comp_perm (σ := σ)
  simpa only [atomCheckCost, Function.comp_apply, smul_eq_mul] using h

/-- Total expected work is minimized by decreasing mass/cost ratio. -/
theorem expectedWork_le_of_antitone {m : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (C : ℝ) (σ : Perm (Fin m)) :
    expectedWork p C ≤ expectedWork (p ∘ σ) C := by
  unfold expectedWork
  rw [tailMass_comp_perm]
  exact add_le_add_left (atomCheckCost_le_of_antitone hp σ) _

/-- Finite path mixture of full-atom-checking adaptive policies. -/
def adaptiveWork {m α : ℕ} (weight : Fin α → ℝ)
    (order : Fin α → Perm (Fin m)) (p : Fin m → ℝ) (C : ℝ) : ℝ :=
  ∑ a : Fin α, weight a * expectedWork (p ∘ order a) C

/-- No full-atom-checking adaptive path mixture beats the best fixed ratio order. -/
theorem expectedWork_le_adaptive {m α : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (C : ℝ) (weight : Fin α → ℝ)
    (hweight_nonneg : ∀ a, 0 ≤ weight a) (hweight_sum : ∑ a, weight a = 1)
    (order : Fin α → Perm (Fin m)) :
    expectedWork p C ≤ adaptiveWork weight order p C := by
  have hterm : ∀ a : Fin α,
      weight a * expectedWork p C ≤ weight a * expectedWork (p ∘ order a) C := by
    intro a
    exact mul_le_mul_of_nonneg_left (expectedWork_le_of_antitone hp C (order a))
      (hweight_nonneg a)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin α))) (fun a _ => hterm a)
  rw [← Finset.sum_mul, hweight_sum, one_mul] at hsum
  exact hsum

/-- Exact unit-cost expected-work recovery from T-2394. -/
theorem unit_cost_expectedWork {m : ℕ} (p : Fin m → ℝ) (C : ℝ) :
    expectedWork p ((m : ℝ) + C) = atomCheckCost p + tailMass p * ((m : ℝ) + C) := rfl

/-- Unit-cost descending-mass optimality, with the exact expected-work formula. -/
theorem unit_cost_optimal {m : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (C : ℝ) (σ : Perm (Fin m)) :
    atomCheckCost p + tailMass p * ((m : ℝ) + C) ≤
      atomCheckCost (p ∘ σ) + tailMass (p ∘ σ) * ((m : ℝ) + C) := by
  exact expectedWork_le_of_antitone hp ((m : ℝ) + C) σ

/-- Residual lower bound in the adaptive full-checking model. -/
theorem adaptive_residual_sqrt_lower_bound {m α : ℕ} {p : Fin m → ℝ}
    (hp : Antitone p) (r c : ℝ) (weight : Fin α → ℝ)
    (hweight_nonneg : ∀ a, 0 ≤ weight a) (hweight_sum : ∑ a, weight a = 1)
    (order : Fin α → Perm (Fin m)) :
    atomCheckCost p + tailMass p * (c * Real.sqrt (r - m)) ≤
      adaptiveWork weight order p (c * Real.sqrt (r - m)) := by
  exact expectedWork_le_adaptive hp (c * Real.sqrt (r - m)) weight
    hweight_nonneg hweight_sum order

end CostSensitiveHeavyAtom
