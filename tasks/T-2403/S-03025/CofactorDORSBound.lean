import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Cofactor Composite-Order (`N = h * r`) Coset-Fiber Conditional Min-Entropy & DORS Bounds in Lean 4

This standalone Lean 4 + Mathlib file proves the finite generic-group coset-fiber conditional
min-entropy bound and DORS noisy side-channel leakage bounds for composite-order cofactor cyclic
groups `ZMod (h * r)` (`h ≥ 1`, `r` prime), supporting T-2403:

1. **Coset-Fiber Decomposition & Collision Dichotomy (`ZMod (h * r) ≃ Fin h × ZMod r`)**:
   - `cosetPoint_injective`, `cosetPoint_bijective`, `sum_zmod_eq_sum_cosets`.
   - `cofactor_coset_collision_dichotomy`: Any two affine-linear forms `L₁, L₂` over `ZMod (h * r)`
     either agree on all of coset `c : Fin h` or collide on at most one fiber element `y : ZMod r`.
   - `cofactor_coset_recovered_card_le`: On every coset `c : Fin h`, a `q`-query generic-group
     adversary recovers at most `1 + Nat.choose (q + 2) 2` residues in `ZMod r`.

2. **Coset-Fiber Top-`K`, Conditional Min-Entropy, and DORS Bounds for `N = h * r`**:
   - `cofactor_coset_topK_bound`:
     `weightedSucc μ adv ≤ ∑ c : Fin h, topKMass (fun y => μ (cosetPoint c y)) (1 + C(q + 2, 2))`.
   - `cofactor_coset_min_entropy_bound`:
     `weightedSucc μ adv ≤ (1 + C(q + 2, 2)) * ∑ c : Fin h, cosetMaxMass μ c`.
   - `cofactor_dors_conditional_min_entropy_bound`:
     For any finite leakage alphabet `γ` and joint distribution `P : ZMod (h * r) × γ → ℚ` (`P ≥ 0`):
     `∑ y : γ, weightedSucc (P · y) (adv y) ≤ (1 + C(q + 2, 2)) * ∑ y : γ, ∑ c : Fin h, cosetMaxMass (P · y) c`.

3. **Data-Processing Monotonicity Under Noisy Side-Channel Composition & Uniform Collapse**:
   - `cofactor_dors_data_processing_le`: Passing leakage through any row-stochastic channel
     `W : γ → γ' → ℚ` (`W ≥ 0`, `∑ y', W y y' = 1`) cannot increase the coset-fiber conditional
     min-entropy bound:
     `∑ y', ∑ c, cosetMaxMass (channelPush P W · y') c ≤ ∑ y, ∑ c, cosetMaxMass (P · y) c`.
   - `cofactor_dors_uniform_collapse`: Under independent / no-leakage `P(x, y) = pY y / (h * r)`
     with `∑ y, pY y = 1`, the coset-fiber DORS bound collapses identically to `(1 + C(q + 2, 2)) / r`,
     independent of cofactor `h`.
   - `cofactor_shoup_uniform_bound`: Uniform Shoup barrier `Pr_unif[succ] ≤ (1 + C(q + 2, 2)) / r`.

4. **Explicit 4-Bit Binary Symmetric Channel (BSC) Instantiation (`Fin 16`)**:
   - `bsc4_row_sum_eq_one`: Exact proof that the 4-bit BSC transition kernel
     `bsc4Kernel ε b y = (1 - ε)^(4 - hamming4 b y) * ε^(hamming4 b y)` is row-stochastic for every `ε : ℚ`.
   - `cofactor_bsc4_dors_bound` & `cofactor_bsc4_noiseless_dominates`:
     Explicit 4-bit BSC composite-order DORS ceiling and proof that noisy 4-bit BSC leakage
     (`0 ≤ ε ≤ 1`) never exceeds the noiseless (`ε = 0`) coset-fiber conditional min-entropy ceiling.
   - `cofactor_bsc4_half_collapse`: At `ε = 1/2`, the 4-bit BSC DORS bound collapses identically
     to `(1 + C(q + 2, 2)) / r` for every cofactor `h ≥ 1`.
-/

namespace CofactorDORSBound

open Finset BigOperators

/-- An affine-linear group element `a + b * X` in `ZMod N`. -/
structure LinearForm (N : ℕ) where
  a : ZMod N
  b : ZMod N
deriving DecidableEq

/-- Evaluation of `a + b * X` at `x : ZMod N`. -/
def LinearForm.eval {N : ℕ} (L : LinearForm N) (x : ZMod N) : ZMod N :=
  L.a + L.b * x

/-- A `q`-query generic-group adversary transcript over `ZMod N`: `q + 2` linear forms
(inputs `(P, Q)` plus `q` group queries) and a deterministic guess map from the pairwise
collision matrix to `ZMod N`. -/
structure CompositeAdversary (N q : ℕ) where
  forms : Fin (q + 2) → LinearForm N
  guess : (Fin (q + 2) → Fin (q + 2) → Bool) → ZMod N

/-- Pairwise collision-pattern matrix induced by secret `x : ZMod N`. -/
def collisionPattern {N q : ℕ} (adv : CompositeAdversary N q) (x : ZMod N) :
    Fin (q + 2) → Fin (q + 2) → Bool :=
  fun i j => decide ((adv.forms i).eval x = (adv.forms j).eval x)

/-- Secret `x : ZMod N` is recovered by `adv` when `adv.guess (collisionPattern adv x) = x`. -/
def recovers {N q : ℕ} (adv : CompositeAdversary N q) (x : ZMod N) : Prop :=
  adv.guess (collisionPattern adv x) = x

instance {N q : ℕ} (adv : CompositeAdversary N q) (x : ZMod N) :
    Decidable (recovers adv x) :=
  inferInstanceAs (Decidable (adv.guess (collisionPattern adv x) = x))

/-- Explicit coset-fiber parameterization of `ZMod (h * r)` by `(c : Fin h, y : ZMod r)`:
`cosetPoint c y = c.val + h * y.val (mod h * r)`. -/
def cosetPoint {h r : ℕ} (c : Fin h) (y : ZMod r) : ZMod (h * r) :=
  ((c.val + h * y.val : ℕ) : ZMod (h * r))

lemma cosetPoint_injective {h r : ℕ} [NeZero h] [NeZero r] :
    Function.Injective (fun u : Fin h × ZMod r => cosetPoint u.1 u.2) := by
  intro ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ heq
  have hh : 0 < h := NeZero.pos h
  have hlt1 : c₁.val + h * y₁.val < h * r := by
    have hc : c₁.val < h := c₁.isLt
    have hy : y₁.val < r := ZMod.val_lt y₁
    have h1 : h * y₁.val + h ≤ h * r := by
      calc h * y₁.val + h = h * (y₁.val + 1) := by ring
        _ ≤ h * r := Nat.mul_le_mul_left h hy
    omega
  have hlt2 : c₂.val + h * y₂.val < h * r := by
    have hc : c₂.val < h := c₂.isLt
    have hy : y₂.val < r := ZMod.val_lt y₂
    have h1 : h * y₂.val + h ≤ h * r := by
      calc h * y₂.val + h = h * (y₂.val + 1) := by ring
        _ ≤ h * r := Nat.mul_le_mul_left h hy
    omega
  have hval : (cosetPoint c₁ y₁).val = (cosetPoint c₂ y₂).val := congrArg ZMod.val heq
  unfold cosetPoint at hval
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  have hmod : c₁.val = c₂.val := by
    have h1 : (c₁.val + h * y₁.val) % h = c₁.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c₁.isLt]
    have h2 : (c₂.val + h * y₂.val) % h = c₂.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c₂.isLt]
    rw [← h1, hval, h2]
  have hdiv : y₁.val = y₂.val := by
    have hmul : h * y₁.val = h * y₂.val := by omega
    exact Nat.eq_of_mul_eq_mul_left hh hmul
  exact Prod.ext (Fin.ext hmod) (ZMod.val_injective r hdiv)

lemma cosetPoint_bijective {h r : ℕ} [NeZero h] [NeZero r] :
    Function.Bijective (fun u : Fin h × ZMod r => cosetPoint u.1 u.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨cosetPoint_injective, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card r, ZMod.card (h * r)]

lemma sum_zmod_eq_sum_cosets {h r : ℕ} [NeZero h] [NeZero r] {M : Type*} [AddCommMonoid M]
    (f : ZMod (h * r) → M) :
    (∑ x : ZMod (h * r), f x) = ∑ c : Fin h, ∑ y : ZMod r, f (cosetPoint c y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective (fun u : Fin h × ZMod r => cosetPoint u.1 u.2)
    cosetPoint_bijective _ _ (fun _ => rfl)).symm

/-- Colliding residues `y : ZMod r` on coset `c : Fin h` for linear forms `L₁, L₂`. -/
def cosetCollSet {h r : ℕ} [NeZero r] (L₁ L₂ : LinearForm (h * r)) (c : Fin h) : Finset (ZMod r) :=
  Finset.univ.filter (fun y : ZMod r => L₁.eval (cosetPoint c y) = L₂.eval (cosetPoint c y))

/-- **Theorem 1 (Cofactor Coset-Fiber Collision Dichotomy)**:
Over `ZMod (h * r)` (`h > 0`, `r` prime), for any linear forms `L₁, L₂` and coset `c : Fin h`,
either `L₁` and `L₂` agree on ALL `y : ZMod r` in coset `c`, or on AT MOST ONE `y : ZMod r`. -/
theorem cofactor_coset_collision_dichotomy {h r : ℕ} [NeZero h] [Fact (Nat.Prime r)]
    (L₁ L₂ : LinearForm (h * r)) (c : Fin h) :
    cosetCollSet L₁ L₂ c = Finset.univ ∨ (cosetCollSet L₁ L₂ c).card ≤ 1 := by
  have hh : 0 < h := NeZero.pos h
  have hr : Nat.Prime r := Fact.out
  by_cases hle : (cosetCollSet L₁ L₂ c).card ≤ 1
  · exact Or.inr hle
  · left
    have hgt : 1 < (cosetCollSet L₁ L₂ c).card := Nat.lt_of_not_ge hle
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp hgt
    have he1 : L₁.eval (cosetPoint c y₁) = L₂.eval (cosetPoint c y₁) :=
      (Finset.mem_filter.mp hy₁).2
    have he2 : L₁.eval (cosetPoint c y₂) = L₂.eval (cosetPoint c y₂) :=
      (Finset.mem_filter.mp hy₂).2
    have hsub_zmod :
        (L₁.b - L₂.b) * ((h : ZMod (h * r)) * ((y₁.val : ZMod (h * r)) - (y₂.val : ZMod (h * r)))) = 0 := by
      unfold LinearForm.eval cosetPoint at he1 he2
      push_cast at he1 he2
      linear_combination he1 - he2
    have hdvd_hr : ((h * r : ℕ) : ℤ) ∣
        (((L₁.b - L₂.b).val : ℤ) * (h : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ))) := by
      have hz0 : ((((L₁.b - L₂.b).val : ℤ) * (h : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ)) : ℤ) : ZMod (h * r)) = 0 := by
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        linear_combination hsub_zmod
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (h * r)).mp hz0
    have hdvd_r : (r : ℤ) ∣ (((L₁.b - L₂.b).val : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ))) := by
      obtain ⟨k, hk⟩ := hdvd_hr
      refine ⟨k, ?_⟩
      have hh0 : (h : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hh)
      have hmul : (h : ℤ) * (((L₁.b - L₂.b).val : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ))) =
          (h : ℤ) * ((r : ℤ) * k) := by
        push_cast at hk
        linarith
      exact mul_left_cancel₀ hh0 hmul
    have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    have hnot_y : ¬ ((r : ℤ) ∣ ((y₁.val : ℤ) - (y₂.val : ℤ))) := by
      intro hd
      apply hne
      have hz : ((((y₁.val : ℤ) - (y₂.val : ℤ)) : ℤ) : ZMod r) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hd
      simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
      exact sub_eq_zero.mp hz
    have hr_dvd_b : (r : ℤ) ∣ ((L₁.b - L₂.b).val : ℤ) :=
      (hr_int.dvd_or_dvd hdvd_r).resolve_right hnot_y
    have hbh0 : (L₁.b - L₂.b) * (h : ZMod (h * r)) = 0 := by
      obtain ⟨t, ht⟩ := hr_dvd_b
      have hdvd_bh : ((h * r : ℕ) : ℤ) ∣ (((L₁.b - L₂.b).val : ℤ) * (h : ℤ)) := by
        refine ⟨t, ?_⟩
        push_cast
        rw [ht]
        ring
      have hz : ((((L₁.b - L₂.b).val : ℤ) * (h : ℤ) : ℤ) : ZMod (h * r)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (h * r)).mpr hdvd_bh
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
      exact hz
    ext y
    simp only [cosetCollSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    unfold LinearForm.eval cosetPoint at he1 ⊢
    push_cast at he1 ⊢
    have hdiff : L₁.a + L₁.b * ((c.val : ZMod (h * r)) + (h : ZMod (h * r)) * (y.val : ZMod (h * r))) -
        (L₂.a + L₂.b * ((c.val : ZMod (h * r)) + (h : ZMod (h * r)) * (y.val : ZMod (h * r)))) =
        (L₁.a + L₁.b * ((c.val : ZMod (h * r)) + (h : ZMod (h * r)) * (y₁.val : ZMod (h * r))) -
        (L₂.a + L₂.b * ((c.val : ZMod (h * r)) + (h : ZMod (h * r)) * (y₁.val : ZMod (h * r))))) +
        ((L₁.b - L₂.b) * (h : ZMod (h * r))) * ((y.val : ZMod (h * r)) - (y₁.val : ZMod (h * r))) := by
      ring
    rw [he1, sub_self, zero_add, hbh0, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Strict index pairs `(i, j)` with `i < j` in `Fin n`. -/
def strictPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)

lemma card_strictPairs (n : ℕ) : (strictPairs n).card = Nat.choose n 2 := by
  induction n with
  | zero => simp [strictPairs]
  | succ n ih =>
    have hsplit : (strictPairs (n + 1)).card = (strictPairs n).card + n := by
      let S_old := (strictPairs (n + 1)).filter (fun ij => ij.2.val < n)
      let S_new := (strictPairs (n + 1)).filter (fun ij => ¬ (ij.2.val < n))
      have hdisj : Disjoint S_old S_new := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hunion : S_old ∪ S_new = strictPairs (n + 1) := by
        ext x
        simp only [S_old, S_new, Finset.mem_union, Finset.mem_filter]
        tauto
      have hpart : (strictPairs (n + 1)).card = S_old.card + S_new.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hold : S_old.card = (strictPairs n).card := by
        refine Finset.card_bij
          (fun ij hij => (⟨ij.1.val, by
            simp only [S_old, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            have : ij.1.val < ij.2.val := hij.1
            omega⟩, ⟨ij.2.val, by
            simp only [S_old, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            exact hij.2⟩))
          (fun ij hij => ?_)
          (fun a ha b hb heq => ?_)
          (fun uv huv => ?_)
        · simp only [S_old, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
          exact hij.1
        · simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
          exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
        · simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv
          refine ⟨(⟨uv.1.val, Nat.lt_succ_of_lt uv.1.isLt⟩, ⟨uv.2.val, Nat.lt_succ_of_lt uv.2.isLt⟩), ?_, ?_⟩
          · simp only [S_old, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨huv, uv.2.isLt⟩
          · rfl
      have hnew : S_new.card = n := by
        have hbij : S_new.card = (Finset.range n).card := by
          refine Finset.card_bij
            (fun ij _ => ij.1.val)
            (fun ij hij => ?_)
            (fun a ha b hb heq => ?_)
            (fun k hk => ?_)
          · simp only [S_new, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            have h1 : ij.1.val < ij.2.val := hij.1
            have h2 : ij.2.val = n := by omega
            rw [Finset.mem_range]
            omega
          · simp only [S_new, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have ha2 : a.2.val = n := by omega
            have hb2 : b.2.val = n := by omega
            exact Prod.ext (Fin.ext heq) (Fin.ext (ha2.trans hb2.symm))
          · rw [Finset.mem_range] at hk
            refine ⟨(⟨k, Nat.lt_succ_of_lt hk⟩, ⟨n, Nat.lt_succ_self n⟩), ?_, rfl⟩
            simp only [S_new, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hk, by omega⟩
        simpa using hbij
      omega
    rw [hsplit, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

def informativePairs {h r q : ℕ} [NeZero r] (adv : CompositeAdversary (h * r) q) (c : Fin h) :
    Finset (Fin (q + 2) × Fin (q + 2)) :=
  (strictPairs (q + 2)).filter (fun ij => cosetCollSet (adv.forms ij.1) (adv.forms ij.2) c ≠ Finset.univ)

def cosetBad {h r q : ℕ} [NeZero r] (adv : CompositeAdversary (h * r) q) (c : Fin h) : Finset (ZMod r) :=
  (informativePairs adv c).biUnion (fun ij => cosetCollSet (adv.forms ij.1) (adv.forms ij.2) c)

theorem coset_bad_card_le {h r q : ℕ} [NeZero h] [Fact (Nat.Prime r)]
    (adv : CompositeAdversary (h * r) q) (c : Fin h) :
    (cosetBad adv c).card ≤ Nat.choose (q + 2) 2 := by
  calc
    (cosetBad adv c).card
      ≤ ∑ ij ∈ informativePairs adv c, (cosetCollSet (adv.forms ij.1) (adv.forms ij.2) c).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ij ∈ informativePairs adv c, 1 := by
        apply Finset.sum_le_sum
        intro ij hij
        have hne : cosetCollSet (adv.forms ij.1) (adv.forms ij.2) c ≠ Finset.univ :=
          (Finset.mem_filter.mp hij).2
        exact (cofactor_coset_collision_dichotomy (adv.forms ij.1) (adv.forms ij.2) c).resolve_left hne
    _ = (informativePairs adv c).card := by simp
    _ ≤ (strictPairs (q + 2)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Nat.choose (q + 2) 2 := card_strictPairs (q + 2)

theorem coset_collision_pattern_eq_outside_bad {h r q : ℕ} [Fact (Nat.Prime r)]
    (adv : CompositeAdversary (h * r) q) (c : Fin h)
    {y₁ y₂ : ZMod r} (h1 : y₁ ∉ cosetBad adv c) (h2 : y₂ ∉ cosetBad adv c) :
    collisionPattern adv (cosetPoint c y₁) = collisionPattern adv (cosetPoint c y₂) := by
  funext i j
  unfold collisionPattern
  have hiff : ∀ u v : Fin (q + 2), u < v →
      ((adv.forms u).eval (cosetPoint c y₁) = (adv.forms v).eval (cosetPoint c y₁) ↔
       (adv.forms u).eval (cosetPoint c y₂) = (adv.forms v).eval (cosetPoint c y₂)) := by
    intro u v huv
    by_cases hall : cosetCollSet (adv.forms u) (adv.forms v) c = Finset.univ
    · have hm1 : y₁ ∈ cosetCollSet (adv.forms u) (adv.forms v) c := by rw [hall]; exact Finset.mem_univ _
      have hm2 : y₂ ∈ cosetCollSet (adv.forms u) (adv.forms v) c := by rw [hall]; exact Finset.mem_univ _
      exact ⟨fun _ => (Finset.mem_filter.mp hm2).2, fun _ => (Finset.mem_filter.mp hm1).2⟩
    · have hinf : (u, v) ∈ informativePairs adv c := by
        simp only [informativePairs, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huv, hall⟩
      have hn1 : y₁ ∉ cosetCollSet (adv.forms u) (adv.forms v) c := fun hm =>
        h1 (Finset.mem_biUnion.mpr ⟨(u, v), hinf, hm⟩)
      have hn2 : y₂ ∉ cosetCollSet (adv.forms u) (adv.forms v) c := fun hm =>
        h2 (Finset.mem_biUnion.mpr ⟨(u, v), hinf, hm⟩)
      simp only [cosetCollSet, Finset.mem_filter, Finset.mem_univ, true_and] at hn1 hn2
      exact ⟨fun h => False.elim (hn1 h), fun h => False.elim (hn2 h)⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact decide_eq_decide.mpr (hiff i j hij)
  · simp
  · exact decide_eq_decide.mpr (by
      have := hiff j i hji
      exact ⟨fun h => (this.mp h.symm).symm, fun h => (this.mpr h.symm).symm⟩)

def cosetRecovered {h r q : ℕ} [NeZero r] (adv : CompositeAdversary (h * r) q) (c : Fin h) :
    Finset (ZMod r) :=
  Finset.univ.filter (fun y : ZMod r => recovers adv (cosetPoint c y))

/-- **Theorem 2 (Cofactor Coset Recovery Cardinality Bound)**:
On every coset `c : Fin h`, `adv` recovers at most `1 + Nat.choose (q + 2) 2` fiber elements. -/
theorem cofactor_coset_recovered_card_le {h r q : ℕ} [NeZero h] [Fact (Nat.Prime r)]
    (adv : CompositeAdversary (h * r) q) (c : Fin h) :
    (cosetRecovered adv c).card ≤ 1 + Nat.choose (q + 2) 2 := by
  let R := cosetRecovered adv c
  let B := cosetBad adv c
  let G := R \ B
  have hG_le_one : G.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    have hr1 : recovers adv (cosetPoint c y₁) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₁).1).2
    have hr2 : recovers adv (cosetPoint c y₂) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₂).1).2
    have hb1 : y₁ ∉ B := (Finset.mem_sdiff.mp hy₁).2
    have hb2 : y₂ ∉ B := (Finset.mem_sdiff.mp hy₂).2
    have hpat := coset_collision_pattern_eq_outside_bad adv c hb1 hb2
    unfold recovers at hr1 hr2
    have hcp : cosetPoint c y₁ = cosetPoint c y₂ := by
      calc cosetPoint c y₁ = adv.guess (collisionPattern adv (cosetPoint c y₁)) := hr1.symm
        _ = adv.guess (collisionPattern adv (cosetPoint c y₂)) := by rw [hpat]
        _ = cosetPoint c y₂ := hr2
    have hinj := cosetPoint_injective (h := h) (r := r) (a₁ := (c, y₁)) (a₂ := (c, y₂)) hcp
    exact congrArg Prod.snd hinj
  have hsub : R ⊆ G ∪ B := by
    intro y hy
    by_cases hb : y ∈ B
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hb⟩)
  calc
    R.card ≤ (G ∪ B).card := Finset.card_le_card hsub
    _ ≤ G.card + B.card := Finset.card_union_le G B
    _ ≤ 1 + Nat.choose (q + 2) 2 := Nat.add_le_add hG_le_one (coset_bad_card_le adv c)

/-- Weighted success probability of `adv` under `μ : ZMod N → ℚ`. -/
def weightedSucc {N q : ℕ} [NeZero N] (μ : ZMod N → ℚ) (adv : CompositeAdversary N q) : ℚ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod N => recovers adv x), μ x

lemma boundedSubsets_nonempty {r : ℕ} [NeZero r] (K : ℕ) :
    ((Finset.univ : Finset (Finset (ZMod r))).filter (fun S => S.card ≤ K)).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩

def topKMass {r : ℕ} [NeZero r] (w : ZMod r → ℚ) (K : ℕ) : ℚ :=
  ((Finset.univ : Finset (Finset (ZMod r))).filter (fun S => S.card ≤ K)).sup'
    (boundedSubsets_nonempty K)
    (fun S => ∑ y ∈ S, w y)

lemma sum_le_topKMass {r : ℕ} [NeZero r] (w : ZMod r → ℚ) (K : ℕ)
    (S : Finset (ZMod r)) (hS : S.card ≤ K) :
    (∑ y ∈ S, w y) ≤ topKMass w K := by
  unfold topKMass
  exact Finset.le_sup' (f := fun T : Finset (ZMod r) => ∑ y ∈ T, w y)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Coset maximum point mass `max_{y : ZMod r} μ(c + h * y)`. -/
def cosetMaxMass {h r : ℕ} [NeZero r] (μ : ZMod (h * r) → ℚ) (c : Fin h) : ℚ :=
  (Finset.univ : Finset (ZMod r)).sup' Finset.univ_nonempty (fun y => μ (cosetPoint c y))

/-- **Theorem 3 (Cofactor Coset-Fiber Top-`K` Bound)**:
`weightedSucc μ adv ≤ ∑ c : Fin h, topKMass (fun y => μ (cosetPoint c y)) (1 + C(q + 2, 2))`. -/
theorem cofactor_coset_topK_bound {h r q : ℕ} [NeZero h] [Fact (Nat.Prime r)]
    (μ : ZMod (h * r) → ℚ) (adv : CompositeAdversary (h * r) q) :
    weightedSucc μ adv ≤
      ∑ c : Fin h, topKMass (fun y : ZMod r => μ (cosetPoint c y)) (1 + Nat.choose (q + 2) 2) := by
  have hsplit : weightedSucc μ adv =
      ∑ c : Fin h, ∑ y ∈ cosetRecovered adv c, μ (cosetPoint c y) := by
    unfold weightedSucc
    rw [Finset.sum_filter, sum_zmod_eq_sum_cosets (M := ℚ)]
    apply Finset.sum_congr rfl
    intro c _
    unfold cosetRecovered
    rw [Finset.sum_filter]
  rw [hsplit]
  apply Finset.sum_le_sum
  intro c _
  exact sum_le_topKMass (fun y => μ (cosetPoint c y)) (1 + Nat.choose (q + 2) 2)
    (cosetRecovered adv c) (cofactor_coset_recovered_card_le adv c)

/-- **Theorem 4 (Cofactor Coset-Fiber Conditional Min-Entropy Bound for `N = h * r`)**:
  `weightedSucc μ adv ≤ (1 + C(q + 2, 2)) * ∑ c : Fin h, max_{y : ZMod r} μ(c + h * y)`. -/
theorem cofactor_coset_min_entropy_bound {h r q : ℕ} [NeZero h] [Fact (Nat.Prime r)]
    (μ : ZMod (h * r) → ℚ) (hμ : ∀ x, 0 ≤ μ x) (adv : CompositeAdversary (h * r) q) :
    weightedSucc μ adv ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * ∑ c : Fin h, cosetMaxMass μ c := by
  have h1 := cofactor_coset_topK_bound μ adv
  have h2 : ∀ c : Fin h,
      topKMass (fun y : ZMod r => μ (cosetPoint c y)) (1 + Nat.choose (q + 2) 2) ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * cosetMaxMass μ c := by
    intro c
    unfold topKMass
    apply Finset.sup'_le
    intro S hS
    have hcard : S.card ≤ 1 + Nat.choose (q + 2) 2 := (Finset.mem_filter.mp hS).2
    have hmax_nn : 0 ≤ cosetMaxMass μ c :=
      le_trans (hμ (cosetPoint c 0))
        (Finset.le_sup' (f := fun y : ZMod r => μ (cosetPoint c y)) (Finset.mem_univ 0))
    calc
      ∑ y ∈ S, μ (cosetPoint c y)
        ≤ ∑ _y ∈ S, cosetMaxMass μ c :=
          Finset.sum_le_sum (fun y _ =>
            Finset.le_sup' (f := fun z : ZMod r => μ (cosetPoint c z)) (Finset.mem_univ y))
      _ = (S.card : ℚ) * cosetMaxMass μ c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * cosetMaxMass μ c :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hmax_nn
  calc
    weightedSucc μ adv
      ≤ ∑ c : Fin h, topKMass (fun y : ZMod r => μ (cosetPoint c y)) (1 + Nat.choose (q + 2) 2) := h1
    _ ≤ ∑ c : Fin h, ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * cosetMaxMass μ c :=
        Finset.sum_le_sum (fun c _ => h2 c)
    _ = ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) * ∑ c : Fin h, cosetMaxMass μ c := by
        rw [← Finset.mul_sum]

/-- **Theorem 5 (Cofactor DORS Conditional Min-Entropy Bound on `ZMod (h * r)`)**:
For any finite leakage alphabet `γ`, nonnegative joint distribution `P : ZMod (h * r) × γ → ℚ`,
and leakage-adaptive adversary family `adv : γ → CompositeAdversary (h * r) q`:
  `∑ y : γ, weightedSucc (P · y) (adv y) ≤ (1 + C(q + 2, 2)) * ∑ y : γ, ∑ c : Fin h, cosetMaxMass (P · y) c`. -/
theorem cofactor_dors_conditional_min_entropy_bound {h r q : ℕ} {γ : Type*} [Fintype γ]
    [NeZero h] [Fact (Nat.Prime r)]
    (P : ZMod (h * r) × γ → ℚ) (hP : ∀ x y, 0 ≤ P (x, y))
    (adv : γ → CompositeAdversary (h * r) q) :
    (∑ y : γ, weightedSucc (fun x => P (x, y)) (adv y)) ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) *
        ∑ y : γ, ∑ c : Fin h, cosetMaxMass (fun x => P (x, y)) c := by
  calc
    ∑ y : γ, weightedSucc (fun x => P (x, y)) (adv y)
      ≤ ∑ y : γ, ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) *
          ∑ c : Fin h, cosetMaxMass (fun x => P (x, y)) c :=
        Finset.sum_le_sum (fun y _ =>
          cofactor_coset_min_entropy_bound (fun x => P (x, y)) (fun x => hP x y) (adv y))
    _ = ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) *
          ∑ y : γ, ∑ c : Fin h, cosetMaxMass (fun x => P (x, y)) c := by
        rw [← Finset.mul_sum]

/-- Pushforward of joint distribution `P(x, y)` through a channel `W : γ → γ' → ℚ`. -/
def channelPush {N : ℕ} {γ γ' : Type*} [Fintype γ]
    (P : ZMod N × γ → ℚ) (W : γ → γ' → ℚ) : ZMod N × γ' → ℚ :=
  fun u => ∑ y : γ, P (u.1, y) * W y u.2

/-- **Theorem 6 (Data-Processing Inequality for Coset-Fiber Conditional Min-Entropy)**:
Post-processing leakage through ANY row-stochastic noisy channel `W : γ → γ' → ℚ` (`W ≥ 0`,
`∑ y', W y y' = 1`) cannot increase the coset-fiber DORS conditional min-entropy sum. -/
theorem cofactor_dors_data_processing_le {h r : ℕ} {γ γ' : Type*} [Fintype γ] [Fintype γ']
    [NeZero h] [Fact (Nat.Prime r)]
    (P : ZMod (h * r) × γ → ℚ) (W : γ → γ' → ℚ)
    (hW_nn : ∀ y y', 0 ≤ W y y') (hW_sum : ∀ y, (∑ y' : γ', W y y') = 1) :
    (∑ y' : γ', ∑ c : Fin h, cosetMaxMass (fun x => channelPush P W (x, y')) c) ≤
      ∑ y : γ, ∑ c : Fin h, cosetMaxMass (fun x => P (x, y)) c := by
  have hpt : ∀ y' : γ', ∀ c : Fin h,
      cosetMaxMass (fun x => channelPush P W (x, y')) c ≤
      ∑ y : γ, cosetMaxMass (fun x => P (x, y)) c * W y y' := by
    intro y' c
    unfold cosetMaxMass channelPush
    apply Finset.sup'_le
    intro z _
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun w : ZMod r => P (cosetPoint c w, y)) (Finset.mem_univ z))
      (hW_nn y y')
  calc
    ∑ y' : γ', ∑ c : Fin h, cosetMaxMass (fun x => channelPush P W (x, y')) c
      ≤ ∑ y' : γ', ∑ c : Fin h, ∑ y : γ, cosetMaxMass (fun x => P (x, y)) c * W y y' :=
        Finset.sum_le_sum (fun y' _ => Finset.sum_le_sum (fun c _ => hpt y' c))
    _ = ∑ c : Fin h, ∑ y : γ, ∑ y' : γ', cosetMaxMass (fun x => P (x, y)) c * W y y' := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_comm]
    _ = ∑ c : Fin h, ∑ y : γ, cosetMaxMass (fun x => P (x, y)) c := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum, hW_sum y, mul_one]
    _ = ∑ y : γ, ∑ c : Fin h, cosetMaxMass (fun x => P (x, y)) c := Finset.sum_comm

/-- **Theorem 7 (No-Leakage / Independent-Channel Collapse to Cofactor-Invariant Shoup Bound)**:
When `P(x, y) = pY y / (h * r)` is independent of `x` (`pY ≥ 0`, `∑ y, pY y = 1`), the coset-fiber
DORS bound collapses identically to `(1 + C(q + 2, 2)) / r`, completely independent of `h`. -/
theorem cofactor_dors_uniform_collapse {h r q : ℕ} {γ : Type*} [Fintype γ]
    [NeZero h] [Fact (Nat.Prime r)]
    (pY : γ → ℚ) (hpY_nn : ∀ y, 0 ≤ pY y) (hpY_sum : (∑ y : γ, pY y) = 1)
    (adv : γ → CompositeAdversary (h * r) q) :
    let P : ZMod (h * r) × γ → ℚ := fun u => pY u.2 / ((h * r : ℕ) : ℚ)
    (∑ y : γ, weightedSucc (fun x => P (x, y)) (adv y)) ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) / (r : ℚ) := by
  intro P
  have hh_pos : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (NeZero.pos h)
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hhr_pos : (0 : ℚ) < ((h * r : ℕ) : ℚ) := by push_cast; exact mul_pos hh_pos hr_pos
  have hP_nn : ∀ x y, 0 ≤ P (x, y) := fun _ y => div_nonneg (hpY_nn y) (le_of_lt hhr_pos)
  have hbnd := cofactor_dors_conditional_min_entropy_bound P hP_nn adv
  have hconst : ∀ y : γ, ∀ c : Fin h, cosetMaxMass (fun x => P (x, y)) c = pY y / ((h * r : ℕ) : ℚ) := by
    intro y c
    unfold cosetMaxMass P
    apply le_antisymm
    · apply Finset.sup'_le; intro _ _; exact le_rfl
    · exact Finset.le_sup' (f := fun _ : ZMod r => pY y / ((h * r : ℕ) : ℚ)) (Finset.mem_univ 0)
  have hsum : (∑ y : γ, ∑ c : Fin h, cosetMaxMass (fun x => P (x, y)) c) = 1 / (r : ℚ) := by
    simp_rw [hconst]
    have hinner : ∀ y : γ, (∑ _c : Fin h, pY y / ((h * r : ℕ) : ℚ)) = pY y / (r : ℚ) := by
      intro y
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hh0 : (h : ℚ) ≠ 0 := ne_of_gt hh_pos
      have hr0 : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
      push_cast
      field_simp [hh0, hr0]
    simp_rw [hinner, ← Finset.sum_div, hpY_sum]
  rw [hsum] at hbnd
  simpa [div_eq_mul_inv] using hbnd

/-- **Theorem 8 (Uniform Cofactor Shoup Barrier)**:
Instantiating `γ = Unit` gives `Pr_unif[succ] ≤ (1 + C(q + 2, 2)) / r` on `ZMod (h * r)`. -/
theorem cofactor_shoup_uniform_bound {h r q : ℕ} [NeZero h] [Fact (Nat.Prime r)]
    (adv : CompositeAdversary (h * r) q) :
    (((Finset.univ.filter (fun x : ZMod (h * r) => recovers adv x)).card : ℚ) / ((h * r : ℕ) : ℚ)) ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) / (r : ℚ) := by
  have h1 := cofactor_dors_uniform_collapse (h := h) (r := r) (q := q) (γ := Unit)
    (fun _ => (1 : ℚ)) (fun _ => by norm_num) (by simp) (fun _ => adv)
  simp only [weightedSucc, Finset.sum_const, nsmul_eq_mul] at h1
  simpa [div_eq_mul_inv] using h1

section BSC4Instantiation

/-- Exact 4-bit binary symmetric channel (BSC) transition weight `W_ε(b, y)` on `Fin 4 → Bool`. -/
def bsc4Kernel (ε : ℚ) (b y : Fin 4 → Bool) : ℚ :=
  ∏ i : Fin 4, if b i = y i then (1 - ε) else ε

lemma bsc4Kernel_nonneg {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (b y : Fin 4 → Bool) :
    0 ≤ bsc4Kernel ε b y := by
  unfold bsc4Kernel
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

/-- **Theorem 9 (4-Bit BSC Row-Stochasticity)**:
For every flip rate `ε : ℚ` and every 4-bit input `b : Fin 4 → Bool`,
`∑ y : Fin 4 → Bool, bsc4Kernel ε b y = 1`. -/
theorem bsc4_row_sum_eq_one (ε : ℚ) (b : Fin 4 → Bool) :
    (∑ y : Fin 4 → Bool, bsc4Kernel ε b y) = 1 := by
  unfold bsc4Kernel
  have h := (Fintype.prod_sum (fun (i : Fin 4) (yi : Bool) =>
    if b i = yi then (1 - ε) else ε)).symm
  rw [h]
  have hbit : ∀ i : Fin 4, (∑ yi : Bool, if b i = yi then (1 - ε) else ε) = 1 := by
    intro i
    cases b i <;> simp
  simp_rw [hbit]
  simp

/-- 4-bit LSB extraction `lsb4 x : Fin 4 → Bool` of `x : ZMod N`. -/
def lsb4 {N : ℕ} (x : ZMod N) : Fin 4 → Bool :=
  fun i => Nat.testBit x.val i.val

/-- Exact joint distribution `P_bsc4(x, y) = (1 / (h * r)) * bsc4Kernel ε (lsb4 x) y` on `ZMod (h * r) × (Fin 4 → Bool)`. -/
def bsc4Joint {h r : ℕ} (ε : ℚ) : ZMod (h * r) × (Fin 4 → Bool) → ℚ :=
  fun u => bsc4Kernel ε (lsb4 u.1) u.2 / ((h * r : ℕ) : ℚ)

/-- Noiseless 4-bit LSB joint distribution `P_0(x, b) = (if lsb4 x = b then 1 else 0) / (h * r)`. -/
def noiseless4Joint {h r : ℕ} : ZMod (h * r) × (Fin 4 → Bool) → ℚ :=
  fun u => (if lsb4 u.1 = u.2 then (1 : ℚ) else 0) / ((h * r : ℕ) : ℚ)

lemma bsc4Joint_eq_channelPush {h r : ℕ} (ε : ℚ) (u : ZMod (h * r) × (Fin 4 → Bool)) :
    bsc4Joint (h := h) (r := r) ε u = channelPush (noiseless4Joint (h := h) (r := r)) (bsc4Kernel ε) u := by
  unfold bsc4Joint channelPush noiseless4Joint
  have hterm : ∀ b : Fin 4 → Bool,
      ((if lsb4 u.1 = b then (1 : ℚ) else 0) / ((h * r : ℕ) : ℚ)) * bsc4Kernel ε b u.2 =
      if lsb4 u.1 = b then bsc4Kernel ε (lsb4 u.1) u.2 / ((h * r : ℕ) : ℚ) else 0 := by
    intro b
    split_ifs with h
    · rw [← h]; ring
    · ring
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Theorem 10 (Explicit 4-Bit BSC Composite-Order DORS Bound & Noiseless Dominance)**:
For any `0 ≤ ε ≤ 1`, cofactor `h ≥ 1`, prime `r`, and leakage-adaptive `q`-query adversary `adv`:
  `Pr_bsc4(ε)[succ] ≤ (1 + C(q + 2, 2)) * ∑ y, ∑ c, cosetMaxMass (bsc4Joint ε · y) c`
                   `≤ (1 + C(q + 2, 2)) * ∑ b, ∑ c, cosetMaxMass (noiseless4Joint · b) c`. -/
theorem cofactor_bsc4_dors_and_noiseless_dominance {h r q : ℕ} [NeZero h] [Fact (Nat.Prime r)]
    (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (adv : (Fin 4 → Bool) → CompositeAdversary (h * r) q) :
    (∑ y : Fin 4 → Bool, weightedSucc (fun x => bsc4Joint (h := h) (r := r) ε (x, y)) (adv y)) ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) *
        ∑ y : Fin 4 → Bool, ∑ c : Fin h, cosetMaxMass (fun x => bsc4Joint (h := h) (r := r) ε (x, y)) c ∧
    ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) *
        ∑ y : Fin 4 → Bool, ∑ c : Fin h, cosetMaxMass (fun x => bsc4Joint (h := h) (r := r) ε (x, y)) c ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) *
        ∑ b : Fin 4 → Bool, ∑ c : Fin h, cosetMaxMass (fun x => noiseless4Joint (h := h) (r := r) (x, b)) c := by
  have hh_pos : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (NeZero.pos h)
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hhr_pos : (0 : ℚ) < ((h * r : ℕ) : ℚ) := by push_cast; exact mul_pos hh_pos hr_pos
  have hP_nn : ∀ x y, 0 ≤ bsc4Joint (h := h) (r := r) ε (x, y) := fun x y =>
    div_nonneg (bsc4Kernel_nonneg h0 h1 (lsb4 x) y) (le_of_lt hhr_pos)
  refine ⟨cofactor_dors_conditional_min_entropy_bound (bsc4Joint ε) hP_nn adv, ?_⟩
  have hK_nn : (0 : ℚ) ≤ ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) := Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_left _ hK_nn
  have hdp := cofactor_dors_data_processing_le (h := h) (r := r)
    (noiseless4Joint (h := h) (r := r)) (bsc4Kernel ε)
    (bsc4Kernel_nonneg h0 h1) (bsc4_row_sum_eq_one ε)
  have hfn : ∀ y : Fin 4 → Bool,
      (fun x : ZMod (h * r) => bsc4Joint (h := h) (r := r) ε (x, y)) =
      (fun x : ZMod (h * r) => channelPush (noiseless4Joint (h := h) (r := r)) (bsc4Kernel ε) (x, y)) := by
    intro y; funext x; exact bsc4Joint_eq_channelPush ε (x, y)
  simp_rw [hfn]
  exact hdp

/-- **Theorem 11 (Exact `ε = 1/2` BSC Collapse to Cofactor-Invariant Shoup Bound)**:
At `ε = 1/2`, `bsc4Kernel (1/2) b y = 1/16` identically, so the 4-bit BSC composite-order DORS
success probability is bounded by `(1 + C(q + 2, 2)) / r` for every cofactor `h ≥ 1`. -/
theorem cofactor_bsc4_half_collapse {h r q : ℕ} [NeZero h] [Fact (Nat.Prime r)]
    (adv : (Fin 4 → Bool) → CompositeAdversary (h * r) q) :
    (∑ y : Fin 4 → Bool, weightedSucc (fun x => bsc4Joint (h := h) (r := r) (1 / 2) (x, y)) (adv y)) ≤
      ((1 + Nat.choose (q + 2) 2 : ℕ) : ℚ) / (r : ℚ) := by
  have hker : ∀ b y : Fin 4 → Bool, bsc4Kernel (1 / 2) b y = (1 / 16 : ℚ) := by
    intro b y
    unfold bsc4Kernel
    have hterm : ∀ i : Fin 4, (if b i = y i then (1 - (1 / 2 : ℚ)) else (1 / 2 : ℚ)) = (1 / 2 : ℚ) := by
      intro i; split_ifs <;> norm_num
    simp_rw [hterm]
    norm_num
  have hsum16 : (∑ _y : Fin 4 → Bool, (1 / 16 : ℚ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hcol := cofactor_dors_uniform_collapse (h := h) (r := r) (q := q) (γ := Fin 4 → Bool)
    (fun _ => (1 / 16 : ℚ)) (fun _ => by norm_num) hsum16 adv
  have hfun : ∀ y : Fin 4 → Bool,
      (fun x : ZMod (h * r) => bsc4Joint (h := h) (r := r) (1 / 2) (x, y)) =
      (fun _ : ZMod (h * r) => (1 / 16 : ℚ) / ((h * r : ℕ) : ℚ)) := by
    intro y; funext x; unfold bsc4Joint; rw [hker]
  simp_rw [hfun]
  exact hcol

end BSC4Instantiation

end CofactorDORSBound
