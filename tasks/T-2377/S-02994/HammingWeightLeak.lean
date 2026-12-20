import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Finite Hamming-Weight Timing Side-Channel Bound for Scalar-Multiplication ECDLP

Standalone Lean 4 formalization of the synthetic academic Hamming-weight timing side-channel
model for scalar multiplication `[n]P` in a prime-order cyclic group `Z / r Z`:

- Double-and-add operation cost: `hwCost n = bitLength n + popcount n`.
- Fiber partition: `hwFiber r w = {n : Fin r | hwCost n.val = w}`, with exact partition sum
  `∑ w ∈ image, (hwFiber r w).card = r`.
- Exact fixed-length bitvector weight count:
  `card {b : Fin L → Bool | countTrue b = k} = Nat.choose L k`.
- Multi-trace noisy/blinded posterior candidate sets after `T` observations `obs : Fin T → ℤ`
  with noise radius `eps : ℕ`:
  - Monotonicity (`posterior_antitone_snoc`): adding an observation can only shrink `C`.
  - Exact unblinded collapse (`posterior_unblinded_exact`): at `eps = 0`, `T ≥ 1` valid
    noiseless traces immediately collapse the candidate set to the exact fiber `hwFiber r w₀`.
  - Noisy/blinded interval containment (`posterior_noisy_card_le`): any valid `T`-trace noisy
    observation keeps `n₀` inside the posterior and bounds `|C|` by the sum of fiber sizes in
    the consistent window.
- Fiber-conditioned finite generic-group bound (`fiber_conditioned_generic_bound`):
  Combining an arbitrary leak `f : Fin r → α` with fiber-specific `q`-query generic-group
  transcripts over a prime order `r` recovers at most
  `∑ y ∈ image f, min (fiber f y).card (1 + Nat.choose (q + 2) 2)` secrets out of `r`.
  - `no_query_leak_bound` (`q = 0` / pure leak guessing) gives `≤ (image f).card`.
  - `no_leak_shoup_limit` (constant `f`) recovers the exact Shoup bound
    `min r (1 + Nat.choose (q + 2) 2)`.
-/

namespace HammingWeightLeak

open Finset BigOperators

/-- Binary bit-length of a natural number (`bitLength 0 = 0`, `bitLength n = ⌊log₂ n⌋ + 1`). -/
def bitLength : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitLength ((n + 1) / 2) + 1
termination_by n => n

/-- Binary Hamming weight (number of `1`-bits) of a natural number. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((n + 1) % 2) + popcount ((n + 1) / 2)
termination_by n => n

/-- Synthetic unblinded double-and-add operation-count leak: `W(n) = bitLength(n) + popcount(n)`. -/
def hwCost (n : ℕ) : ℕ :=
  bitLength n + popcount n

/-- Fiber of secrets `n : Fin r` having exact double-and-add cost `w`. -/
def hwFiber (r w : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun n : Fin r => hwCost n.val = w)

/-- Exact fiber partition identity: the cardinalities of all non-empty Hamming-weight cost
fibers sum to `r`. -/
theorem sum_card_hwFiber (r : ℕ) :
    ∑ w ∈ (Finset.univ : Finset (Fin r)).image (fun n => hwCost n.val), (hwFiber r w).card = r := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r)))
    (t := (Finset.univ : Finset (Fin r)).image (fun n => hwCost n.val))
    (f := fun n : Fin r => hwCost n.val)
    (fun n hn => Finset.mem_image_of_mem _ hn)
  simpa [hwFiber] using h.symm

/-- Number of `true` entries in a length-`L` bitvector. -/
def countTrue {L : ℕ} (b : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => b i = true)).card

/-- Exact binomial cardinality of `L`-bit strings of Hamming weight `k`:
`|{b : Fin L → Bool | countTrue b = k}| = Nat.choose L k`. -/
theorem card_bitvec_popcount (L k : ℕ) :
    (Finset.univ.filter (fun b : Fin L → Bool => countTrue b = k)).card = Nat.choose L k := by
  let S := Finset.univ.filter (fun b : Fin L → Bool => countTrue b = k)
  let T := (Finset.univ : Finset (Fin L)).powersetCard k
  let toSet : (Fin L → Bool) → Finset (Fin L) :=
    fun b => Finset.univ.filter (fun i : Fin L => b i = true)
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun b _ => toSet b) ?_ ?_ ?_
    · intro b hb
      have hcnt : countTrue b = k := (Finset.mem_filter.mp hb).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hcnt⟩
    · intro b₁ _ b₂ _ heq
      funext i
      have hiff : b₁ i = true ↔ b₂ i = true := by
        have h1 : i ∈ toSet b₁ ↔ b₁ i = true := by simp [toSet]
        have h2 : i ∈ toSet b₂ ↔ b₂ i = true := by simp [toSet]
        rw [← h1, ← h2, heq]
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold countTrue
        have hfilt : (Finset.univ : Finset (Fin L)).filter (fun i => decide (i ∈ A) = true) = A := by
          ext i
          simp
        rw [hfilt]
        exact hA.2
      · ext i
        simp [toSet]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Bounded-noise consistency predicate for a single timing/weight observation `o : ℤ`
with additive noise radius `eps : ℕ` (models blinded/noisy traces `|o - W(n)| ≤ eps`). -/
def obsConsistent (eps : ℕ) (o : ℤ) (w : ℕ) : Prop :=
  o - (eps : ℤ) ≤ (w : ℤ) ∧ (w : ℤ) ≤ o + (eps : ℤ)

instance (eps : ℕ) (o : ℤ) (w : ℕ) : Decidable (obsConsistent eps o w) :=
  inferInstanceAs (Decidable (o - (eps : ℤ) ≤ (w : ℤ) ∧ (w : ℤ) ≤ o + (eps : ℤ)))

/-- Consistent posterior candidate set in `Fin r` after `T` observations `obs : Fin T → ℤ`
with noise radius `eps : ℕ`. -/
def posteriorSet (r T eps : ℕ) (obs : Fin T → ℤ) : Finset (Fin r) :=
  Finset.univ.filter (fun n : Fin r => ∀ t : Fin T, obsConsistent eps (obs t) (hwCost n.val))

/-- Monotonicity of posterior candidate sets: adding one more observation `(T → T + 1)`
can only shrink or preserve the consistent candidate set. -/
theorem posterior_antitone_snoc (r T eps : ℕ) (obs : Fin (T + 1) → ℤ) :
    posteriorSet r (T + 1) eps obs ⊆ posteriorSet r T eps (fun t => obs t.castSucc) := by
  intro n hn
  simp only [posteriorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
  intro t
  exact hn t.castSucc

/-- Cardinality monotonicity: expected/worst-case candidate count cannot increase with more traces. -/
theorem posterior_card_antitone_snoc (r T eps : ℕ) (obs : Fin (T + 1) → ℤ) :
    (posteriorSet r (T + 1) eps obs).card ≤
      (posteriorSet r T eps (fun t => obs t.castSucc)).card :=
  Finset.card_le_card (posterior_antitone_snoc r T eps obs)

/-- Validity of a true secret: if every trace satisfies `|obs t - W(n₀)| ≤ eps`, then `n₀`
remains in the posterior candidate set for all `T`. -/
theorem true_secret_mem_posterior (r T eps : ℕ) (obs : Fin T → ℤ) (n₀ : Fin r)
    (hvalid : ∀ t : Fin T, obsConsistent eps (obs t) (hwCost n₀.val)) :
    n₀ ∈ posteriorSet r T eps obs := by
  simp only [posteriorSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hvalid

/-- Unblinded exact collapse: with zero noise (`eps = 0`) and `T ≥ 1` valid noiseless traces
`obs t = W(n₀)`, the posterior set collapses immediately to the exact fiber `hwFiber r (hwCost n₀.val)`. -/
theorem posterior_unblinded_exact (r T : ℕ) (hT : 0 < T) (obs : Fin T → ℤ) (n₀ : Fin r)
    (hobs : ∀ t : Fin T, obs t = (hwCost n₀.val : ℤ)) :
    posteriorSet r T 0 obs = hwFiber r (hwCost n₀.val) := by
  ext n
  rw [posteriorSet, hwFiber, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, obsConsistent]
  constructor
  · intro h
    have h0 := h ⟨0, hT⟩
    rw [hobs ⟨0, hT⟩] at h0
    omega
  · intro heq t
    rw [hobs t, heq]
    omega

/-- Noisy/blinded window containment: after `T ≥ 1` valid observations with noise radius `eps`
for true secret `n₀`, every consistent candidate `n` has cost within `[W(n₀) - 2*eps, W(n₀) + 2*eps]`,
so the posterior candidate count is at most the sum of fiber sizes across that window. -/
theorem posterior_noisy_card_le (r T eps : ℕ) (hT : 0 < T) (obs : Fin T → ℤ) (n₀ : Fin r)
    (hvalid : ∀ t : Fin T, obsConsistent eps (obs t) (hwCost n₀.val)) :
    (posteriorSet r T eps obs).card ≤
      ∑ w ∈ Finset.Icc (hwCost n₀.val - 2 * eps) (hwCost n₀.val + 2 * eps),
        (hwFiber r w).card := by
  have hsub : posteriorSet r T eps obs ⊆
      (Finset.Icc (hwCost n₀.val - 2 * eps) (hwCost n₀.val + 2 * eps)).biUnion
        (fun w => hwFiber r w) := by
    intro n hn
    have hn0 : obsConsistent eps (obs ⟨0, hT⟩) (hwCost n.val) :=
      (Finset.mem_filter.mp hn).2 ⟨0, hT⟩
    have hv0 : obsConsistent eps (obs ⟨0, hT⟩) (hwCost n₀.val) := hvalid ⟨0, hT⟩
    unfold obsConsistent at hn0 hv0
    simp only [Finset.mem_biUnion, Finset.mem_Icc, hwFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hwCost n.val, ⟨by omega, by omega⟩, rfl⟩
  calc
    (posteriorSet r T eps obs).card
      ≤ ((Finset.Icc (hwCost n₀.val - 2 * eps) (hwCost n₀.val + 2 * eps)).biUnion
          (fun w => hwFiber r w)).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ Finset.Icc (hwCost n₀.val - 2 * eps) (hwCost n₀.val + 2 * eps),
          (hwFiber r w).card := Finset.card_biUnion_le

/-- An affine-linear group element `a + b * X` in `ZMod p`. -/
structure LinearForm (p : ℕ) where
  a : ZMod p
  b : ZMod p
deriving DecidableEq

/-- Evaluation of a linear form `a + b * X` at `x : ZMod p`. -/
def LinearForm.eval {p : ℕ} (L : LinearForm p) (x : ZMod p) : ZMod p :=
  L.a + L.b * x

/-- Nontrivial collision predicate between two linear forms. -/
def NontrivialCollision {p : ℕ} (L₁ L₂ : LinearForm p) (x : ZMod p) : Prop :=
  L₁ ≠ L₂ ∧ L₁.eval x = L₂.eval x

instance {p : ℕ} [NeZero p] (L₁ L₂ : LinearForm p) (x : ZMod p) :
    Decidable (NontrivialCollision L₁ L₂ x) :=
  inferInstanceAs (Decidable (L₁ ≠ L₂ ∧ L₁.eval x = L₂.eval x))

/-- Over a prime order `p`, two distinct linear forms agree on at most one residue in `ZMod p`. -/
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

/-- A `q`-query generic-group transcript in `ZMod r` produces `q + 2` affine-linear forms. -/
abbrev GroupTranscript (r q : ℕ) := Fin (q + 2) → LinearForm r

/-- Colliding secrets `n : Fin r` for a transcript `tr` over prime order `r`. -/
def collidingSecrets {r q : ℕ} [NeZero r] (tr : GroupTranscript r q) : Finset (Fin r) :=
  (strictPairs (q + 2)).biUnion (fun idx =>
    Finset.univ.filter (fun n : Fin r =>
      NontrivialCollision (tr idx.1) (tr idx.2) (n.val : ZMod r)))

/-- For prime order `r`, a `q`-query transcript triggers nontrivial collisions on at most
`Nat.choose (q + 2) 2` secrets in `Fin r`. -/
theorem collidingSecrets_card_le {r q : ℕ} (hr : Nat.Prime r) (tr : GroupTranscript r q) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    (collidingSecrets tr).card ≤ Nat.choose (q + 2) 2 := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hcast_inj : Function.Injective (fun n : Fin r => (n.val : ZMod r)) := by
    intro a b hab
    have ha : ((a.val : ZMod r)).val = a.val := ZMod.val_natCast_of_lt a.isLt
    have hb : ((b.val : ZMod r)).val = b.val := ZMod.val_natCast_of_lt b.isLt
    exact Fin.ext (ha.symm.trans ((congrArg ZMod.val hab).trans hb))
  calc
    (collidingSecrets tr).card
      ≤ ∑ idx ∈ strictPairs (q + 2),
          (Finset.univ.filter (fun n : Fin r =>
            NontrivialCollision (tr idx.1) (tr idx.2) (n.val : ZMod r))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _idx ∈ strictPairs (q + 2), 1 := by
        apply Finset.sum_le_sum
        intro idx _
        let S := Finset.univ.filter (fun n : Fin r =>
          NontrivialCollision (tr idx.1) (tr idx.2) (n.val : ZMod r))
        let T := Finset.univ.filter (fun x : ZMod r =>
          NontrivialCollision (tr idx.1) (tr idx.2) x)
        have hle : S.card ≤ T.card := by
          refine Finset.card_le_card_of_injOn (fun n : Fin r => (n.val : ZMod r)) ?_ ?_
          · intro n hn
            have hcol := (Finset.mem_filter.mp hn).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩
          · intro a _ b _ hab
            exact hcast_inj hab
        exact le_trans hle (linear_collision_roots_card_le_one hr (tr idx.1) (tr idx.2))
    _ = (strictPairs (q + 2)).card := by simp
    _ = Nat.choose (q + 2) 2 := card_strictPairs (q + 2)

/-- Fiber of secrets `n : Fin r` producing leak observation `y : α`. -/
def leakFiber {r : ℕ} {α : Type*} [DecidableEq α] (f : Fin r → α) (y : α) : Finset (Fin r) :=
  Finset.univ.filter (fun n : Fin r => f n = y)

/-- A leak-conditioned generic-group adversary observes `y = f(n)` and then chooses a
fiber-specific `q`-query transcript `transcript y` and default guess `defaultGuess y`. -/
structure LeakConditionedAdversary (r q : ℕ) (α : Type*) where
  transcript : α → GroupTranscript r q
  defaultGuess : α → Fin r

/-- Set of secrets `n : Fin r` recovered by a leak-conditioned generic-group adversary
given leak map `f : Fin r → α`. -/
def leakSuccessSecrets {r q : ℕ} {α : Type*} [NeZero r]
    (f : Fin r → α) (adv : LeakConditionedAdversary r q α) : Finset (Fin r) :=
  Finset.univ.filter (fun n : Fin r =>
    n = adv.defaultGuess (f n) ∨ n ∈ collidingSecrets (adv.transcript (f n)))

/-- Main finite leak-conditioned generic-group bound:
for any prime order `r`, leak function `f : Fin r → α`, and `q` generic-group queries
conditioned on `f(n)`, the number of recovered secrets is at most
`∑ y ∈ image f, min (leakFiber f y).card (1 + Nat.choose (q + 2) 2)`. -/
theorem fiber_conditioned_generic_bound {r q : ℕ} {α : Type*} [DecidableEq α]
    (hr : Nat.Prime r) (f : Fin r → α) (adv : LeakConditionedAdversary r q α) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    (leakSuccessSecrets f adv).card ≤
      ∑ y ∈ (Finset.univ : Finset (Fin r)).image f,
        min (leakFiber f y).card (1 + Nat.choose (q + 2) 2) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  let imgs := (Finset.univ : Finset (Fin r)).image f
  have hpart : (leakSuccessSecrets f adv).card =
      ∑ y ∈ imgs, ((leakSuccessSecrets f adv).filter (fun n => f n = y)).card := by
    exact Finset.card_eq_sum_card_fiberwise
      (fun n _ => Finset.mem_image_of_mem f (Finset.mem_univ n))
  rw [hpart]
  apply Finset.sum_le_sum
  intro y _
  apply le_min
  · apply Finset.card_le_card
    intro n hn
    have hfy : f n = y := (Finset.mem_filter.mp hn).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩
  · have hsub : (leakSuccessSecrets f adv).filter (fun n => f n = y) ⊆
        {adv.defaultGuess y} ∪ collidingSecrets (adv.transcript y) := by
      intro n hn
      have h1 := (Finset.mem_filter.mp hn).1
      have hfy : f n = y := (Finset.mem_filter.mp hn).2
      have h2 := (Finset.mem_filter.mp h1).2
      rw [hfy] at h2
      rcases h2 with rfl | hcol
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_right _ hcol
    calc
      ((leakSuccessSecrets f adv).filter (fun n => f n = y)).card
        ≤ ({adv.defaultGuess y} ∪ collidingSecrets (adv.transcript y)).card :=
          Finset.card_le_card hsub
      _ ≤ ({adv.defaultGuess y} : Finset (Fin r)).card +
          (collidingSecrets (adv.transcript y)).card := Finset.card_union_le _ _
      _ ≤ 1 + Nat.choose (q + 2) 2 := by
          simp only [Finset.card_singleton]
          exact Nat.add_le_add_left (collidingSecrets_card_le hr (adv.transcript y)) 1

/-- Rational probability version of the leak-conditioned generic-group bound. -/
theorem fiber_conditioned_generic_prob_bound {r q : ℕ} {α : Type*} [DecidableEq α]
    (hr : Nat.Prime r) (f : Fin r → α) (adv : LeakConditionedAdversary r q α) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    ((leakSuccessSecrets f adv).card : ℚ) / (r : ℚ) ≤
      ((∑ y ∈ (Finset.univ : Finset (Fin r)).image f,
        min (leakFiber f y).card (1 + Nat.choose (q + 2) 2) : ℕ) : ℚ) / (r : ℚ) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr.pos
  apply div_le_div_of_nonneg_right _ (le_of_lt hrpos)
  exact_mod_cast fiber_conditioned_generic_bound hr f adv

/-- No-leak limit: when the leak `f` is constant (`f n = c₀`), the bound collapses identically
to the standard Shoup single-group bound `min r (1 + Nat.choose (q + 2) 2)`. -/
theorem no_leak_shoup_limit {r q : ℕ} {α : Type*} [DecidableEq α]
    (hr : Nat.Prime r) (c₀ : α) (adv : LeakConditionedAdversary r q α) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    (leakSuccessSecrets (fun _ : Fin r => c₀) adv).card ≤
      min r (1 + Nat.choose (q + 2) 2) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have h := fiber_conditioned_generic_bound hr (fun _ : Fin r => c₀) adv
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr.pos⟩, Finset.mem_univ _⟩
  have himg : (Finset.univ : Finset (Fin r)).image (fun _ => c₀) = {c₀} :=
    Finset.image_const hne c₀
  have hfib : (leakFiber (fun _ : Fin r => c₀) c₀).card = r := by
    simp [leakFiber]
  rw [himg, Finset.sum_singleton, hfib] at h
  exact h

/-- Pure-leak optimal guessing bound (no group queries): any deterministic guesser `g : α → Fin r`
observing `f(n)` recovers at most `(image f).card` secrets out of `r`. -/
theorem pure_leak_guessing_bound {r : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin r → α) (g : α → Fin r) :
    (Finset.univ.filter (fun n : Fin r => g (f n) = n)).card ≤
      ((Finset.univ : Finset (Fin r)).image f).card := by
  let S := Finset.univ.filter (fun n : Fin r => g (f n) = n)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro n _
    exact Finset.mem_image_of_mem f (Finset.mem_univ n)
  · intro a ha b hb hab
    have ha' : g (f a) = a := (Finset.mem_filter.mp ha).2
    have hb' : g (f b) = b := (Finset.mem_filter.mp hb).2
    calc
      a = g (f a) := ha'.symm
      _ = g (f b) := by rw [hab]
      _ = b := hb'

end HammingWeightLeak
