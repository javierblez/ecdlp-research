import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Shoup Generic Cyclic-Group Collision Probability Upper Bound

This module formalizes the core combinatorial counting step of Shoup's generic group
model lower bound for the discrete logarithm problem in a cyclic group of prime order `r`:

1. Two distinct affine-linear queries `a₁ + b₁ * x` and `a₂ + b₂ * x` over `ZMod r`
   (`r` prime) can collide on at most one scalar `x : ZMod r`.
2. For any `q` pairwise-distinct affine-linear queries over `ZMod r`, the set of hidden
   scalars `x : ZMod r` producing any collision `i < j` has cardinality at most
   `q * (q - 1) / 2` (equivalently `2 * card ≤ q * (q - 1)`).
3. Dividing by `r`, the uniform collision probability is bounded above by
   `q * (q - 1) / (2 * r)`, so achieving probability `≥ 1 / 2` requires `r ≤ q * (q - 1)`
   (the `Ω(√r)` generic lower bound).
-/

namespace ShoupGenericBound

/-- Two distinct affine-linear polynomials over `ZMod r` (`r` prime) agree at most once. -/
theorem linear_collision_card_le_one {r : ℕ} [Fact r.Prime]
    (a₁ b₁ a₂ b₂ : ZMod r) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    (Finset.univ.filter (fun x : ZMod r => a₁ + b₁ * x = a₂ + b₂ * x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  by_cases hb : b₁ = b₂
  · subst hb
    have ha : a₁ = a₂ := add_right_cancel hx
    exact False.elim (hne (Prod.ext ha rfl))
  · have hdiff : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
    have hxy : (b₁ - b₂) * (x - y) = 0 := by
      calc
        (b₁ - b₂) * (x - y)
            = (a₁ + b₁ * x - (a₂ + b₂ * x)) - (a₁ + b₁ * y - (a₂ + b₂ * y)) := by ring
        _ = 0 - 0 := by rw [sub_eq_zero.mpr hx, sub_eq_zero.mpr hy]
        _ = 0 := sub_self 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left hdiff)

/-- Ordered index pairs `(i, j)` in `Fin q × Fin q` with `i < j`. -/
def ltPairs (q : ℕ) : Finset (Fin q × Fin q) :=
  Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)

/-- Twice the number of strictly increasing pairs in `Fin q` equals `q * (q - 1)`. -/
theorem two_mul_card_ltPairs (q : ℕ) : 2 * (ltPairs q).card = q * (q - 1) := by
  let gtPairs : Finset (Fin q × Fin q) := Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1)
  have hcard_eq : (ltPairs q).card = gtPairs.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hdisj : Disjoint (ltPairs q) gtPairs := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hunion : ltPairs q ∪ gtPairs = (Finset.univ : Finset (Fin q)).offDiag := by
    ext ⟨i, j⟩
    simp only [ltPairs, gtPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_offDiag, true_and]
    exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => lt_or_gt_of_ne h⟩
  have hsum : (ltPairs q).card + gtPairs.card = ((Finset.univ : Finset (Fin q)).offDiag).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hsum
  have hmul : q * q - q = q * (q - 1) := by
    cases q with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  omega

/-- The set of hidden scalars `x : ZMod r` that trigger a collision among `q` linear queries. -/
def collisionScalars {r q : ℕ} [Fact r.Prime] (f : Fin q → ZMod r × ZMod r) : Finset (ZMod r) :=
  Finset.univ.filter (fun x : ZMod r =>
    ∃ i j : Fin q, i < j ∧ (f i).1 + (f i).2 * x = (f j).1 + (f j).2 * x)

/-- Core Shoup counting bound: `2 * |collisionScalars f| ≤ q * (q - 1)`. -/
theorem two_mul_collisionScalars_card_le {r q : ℕ} [Fact r.Prime]
    (f : Fin q → ZMod r × ZMod r) (hinj : Function.Injective f) :
    2 * (collisionScalars f).card ≤ q * (q - 1) := by
  have hsub :
      collisionScalars f ⊆
        (ltPairs q).biUnion (fun p =>
          Finset.univ.filter (fun x : ZMod r =>
            (f p.1).1 + (f p.1).2 * x = (f p.2).1 + (f p.2).2 * x)) := by
    intro x hx
    simp only [collisionScalars, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, j, hij, heq⟩
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), ?_, ?_⟩
    · simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hij
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact heq
  have hle_pairs : (collisionScalars f).card ≤ (ltPairs q).card := by
    calc
      (collisionScalars f).card
          ≤ ((ltPairs q).biUnion (fun p =>
              Finset.univ.filter (fun x : ZMod r =>
                (f p.1).1 + (f p.1).2 * x = (f p.2).1 + (f p.2).2 * x))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ p ∈ ltPairs q,
            (Finset.univ.filter (fun x : ZMod r =>
              (f p.1).1 + (f p.1).2 * x = (f p.2).1 + (f p.2).2 * x)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ ltPairs q, 1 := by
            refine Finset.sum_le_sum ?_
            intro p hp
            simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hne : f p.1 ≠ f p.2 := fun h => ne_of_lt hp (hinj h)
            exact linear_collision_card_le_one (f p.1).1 (f p.1).2 (f p.2).1 (f p.2).2 hne
      _ = (ltPairs q).card := by simp
  have h2 := two_mul_card_ltPairs q
  omega

/-- Natural-number form of the collision counting bound: `|collisionScalars f| ≤ q * (q - 1) / 2`. -/
theorem collisionScalars_card_le {r q : ℕ} [Fact r.Prime]
    (f : Fin q → ZMod r × ZMod r) (hinj : Function.Injective f) :
    (collisionScalars f).card ≤ q * (q - 1) / 2 := by
  have h := two_mul_collisionScalars_card_le f hinj
  omega

/-- Uniform collision probability over `ZMod r` is bounded above by `q * (q - 1) / (2 * r)`. -/
theorem shoup_collision_prob_le {r q : ℕ} [Fact r.Prime]
    (f : Fin q → ZMod r × ZMod r) (hinj : Function.Injective f) :
    ((collisionScalars f).card : ℚ) / (r : ℚ) ≤ ((q * (q - 1) : ℕ) : ℚ) / (2 * (r : ℚ)) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by
    exact_mod_cast (Fact.out : r.Prime).pos
  have h2r_pos : (0 : ℚ) < 2 * (r : ℚ) := by linarith
  have hnat : ((2 * (collisionScalars f).card : ℕ) : ℚ) ≤ ((q * (q - 1) : ℕ) : ℚ) := by
    exact_mod_cast two_mul_collisionScalars_card_le f hinj
  rw [div_le_div_iff₀ hr_pos h2r_pos]
  push_cast at hnat ⊢
  nlinarith

/-- Any generic algorithm achieving collision probability `≥ 1 / 2` satisfies `r ≤ q * (q - 1)`. -/
theorem shoup_sqrt_query_lower_bound {r q : ℕ} [Fact r.Prime]
    (f : Fin q → ZMod r × ZMod r) (hinj : Function.Injective f)
    (hprob : (1 : ℚ) / 2 ≤ ((collisionScalars f).card : ℚ) / (r : ℚ)) :
    r ≤ q * (q - 1) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by
    exact_mod_cast (Fact.out : r.Prime).pos
  have hle := le_trans hprob (shoup_collision_prob_le f hinj)
  have h2_pos : (0 : ℚ) < 2 := by linarith
  have h2r_pos : (0 : ℚ) < 2 * (r : ℚ) := by linarith
  rw [div_le_div_iff₀ h2_pos h2r_pos] at hle
  have hq : (r : ℚ) ≤ ((q * (q - 1) : ℕ) : ℚ) := by linarith
  exact_mod_cast hq

end ShoupGenericBound
