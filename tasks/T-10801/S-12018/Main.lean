import Mathlib.Tactic

open Polynomial

namespace ECDLP
namespace GGM

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Collision set of two polynomials over `F`: `{x : P(x) = Q(x)}`. -/
def collisionSet (P Q : F[X]) : Finset F :=
  Finset.univ.filter (fun x => P.eval x = Q.eval x)

/-- Union over all unordered pairs `i < j` of distinct polynomials with equal
evaluation at `x`. -/
def unionCollision (m : ℕ) (P : Fin m → F[X]) : Finset F :=
  Finset.univ.filter (fun x =>
    ∃ i j : Fin m, i < j ∧ P i ≠ P j ∧ (P i).eval x = (P j).eval x)

/-- Winning set `W = C ∪ {x*}` for fallback guess `x*`. -/
def winningSet (m : ℕ) (P : Fin m → F[X]) (xstar : F) : Finset F :=
  insert xstar (unionCollision m P)

/-- (1) Pairwise polynomial collision bound: distinct polynomials of degree at
most `d` agree on at most `d` points of `F`. -/
theorem pair_collision_bound (d : ℕ) (P Q : F[X]) (hne : P ≠ Q)
    (hdegP : P.natDegree ≤ d) (hdegQ : Q.natDegree ≤ d) :
    (collisionSet P Q).card ≤ d := by
  have hsubne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (collisionSet P Q).val ⊆ (P - Q).roots := by
    intro x hx
    rw [Polynomial.mem_roots hsubne]
    have hxeq : P.eval x = Q.eval x := by
      simpa [collisionSet] using hx
    change (P - Q).eval x = 0
    rw [Polynomial.eval_sub, hxeq, sub_self]
  have hcard := Polynomial.card_le_degree_of_subset_roots (p := P - Q)
    (Z := collisionSet P Q) hsub
  have hdeg : (P - Q).natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le P Q) ?_
    exact max_le hdegP hdegQ
  exact le_trans hcard hdeg

/-- Natural-number identity `2 * m.choose 2 = m * (m - 1)`. -/
lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

/-- (2) Union collision bound `2|C| <= d m (m - 1)` for any family of `m`
polynomials of degree at most `d` over `F`. -/
theorem union_collision_bound (m d : ℕ) (P : Fin m → F[X])
    (hdeg : ∀ i, (P i).natDegree ≤ d) :
    2 * (unionCollision m P).card ≤ d * m * (m - 1) := by
  classical
  let pairs : Finset (Fin m × Fin m) :=
    {x ∈ (Finset.univ : Finset (Fin m)) ×ˢ
        (Finset.univ : Finset (Fin m)) | x.1 < x.2}
  let t : Fin m × Fin m → Finset F := fun p =>
    if P p.1 = P p.2 then ∅ else collisionSet (P p.1) (P p.2)
  have hsub : unionCollision m P ⊆ pairs.biUnion t := by
    intro x hx
    simp only [unionCollision, Finset.mem_filter, Finset.mem_univ, true_and]
      at hx
    rcases hx with ⟨i, j, hij, hneq, heq⟩
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), ?_, ?_⟩
    · simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      exact hij
    · have ht : t (i, j) = collisionSet (P i) (P j) := by
        simp [t, hneq]
      rw [ht]
      simp [collisionSet, heq]
  have hcard_union : (unionCollision m P).card ≤
      ∑ p ∈ pairs, (t p).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have ht_le : ∀ p ∈ pairs, (t p).card ≤ d := by
    intro p hp
    simp only [t]
    split_ifs with hEq
    · simp
    · exact pair_collision_bound d (P p.1) (P p.2) hEq
        (hdeg p.1) (hdeg p.2)
  have hsum_le : ∑ p ∈ pairs, (t p).card ≤ ∑ _p ∈ pairs, d :=
    Finset.sum_le_sum ht_le
  have hsum_const : (∑ _p ∈ pairs, d) = pairs.card * d := by
    rw [Finset.sum_const_nat (fun _ _ => rfl)]
  have hpair_card : pairs.card = m.choose 2 := by
    simpa [pairs] using (Finset.card_product_filter_lt (s :=
      (Finset.univ : Finset (Fin m))) (α := Fin m))
  have hC_le : (unionCollision m P).card ≤ m.choose 2 * d := by
    calc
      (unionCollision m P).card ≤ ∑ p ∈ pairs, (t p).card := hcard_union
      _ ≤ ∑ _p ∈ pairs, d := hsum_le
      _ = pairs.card * d := hsum_const
      _ = m.choose 2 * d := by rw [hpair_card]
  calc
    2 * (unionCollision m P).card ≤ 2 * (m.choose 2 * d) :=
      Nat.mul_le_mul_left 2 hC_le
    _ = (2 * m.choose 2) * d := by ring
    _ = (m * (m - 1)) * d := by rw [two_mul_choose_two]
    _ = d * m * (m - 1) := by ring

/-- (3) Winning set bound `2|W| <= d m (m - 1) + 2`. -/
theorem winning_set_bound (m d : ℕ) (P : Fin m → F[X])
    (hdeg : ∀ i, (P i).natDegree ≤ d) (xstar : F) :
    2 * (winningSet m P xstar).card ≤ d * m * (m - 1) + 2 := by
  have hins : (winningSet m P xstar).card ≤
      (unionCollision m P).card + 1 := by
    simpa [winningSet] using
      (Finset.card_insert_le xstar (unionCollision m P))
  have h2 : 2 * (winningSet m P xstar).card ≤
      2 * ((unionCollision m P).card + 1) :=
    Nat.mul_le_mul_left 2 hins
  have hC := union_collision_bound m d P hdeg
  have h2' : 2 * ((unionCollision m P).card + 1) =
      2 * (unionCollision m P).card + 2 := by ring
  rw [h2'] at h2
  exact le_trans h2 (Nat.add_le_add_right hC 2)

/-- (4) Query lower bound: if success probability at least `1/2` (so the
winning set has size at least `r/2`, i.e. `2|W| >= r`) for a finite field of
cardinality `r`, then `d m (m - 1) + 2 >= r` and `d m^2 >= r - 2`. -/
theorem query_lower_bound (r m d : ℕ) (P : Fin m → F[X])
    (hdeg : ∀ i, (P i).natDegree ≤ d) (xstar : F)
    (hwin : r ≤ 2 * (winningSet m P xstar).card) :
    d * m * (m - 1) + 2 ≥ r ∧ d * m ^ 2 ≥ r - 2 := by
  have hwin_bound := winning_set_bound m d P hdeg xstar
  have h1 : r ≤ d * m * (m - 1) + 2 := le_trans hwin hwin_bound
  have hm_le : m * (m - 1) ≤ m * m := by
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  have hdm_le : d * m * (m - 1) ≤ d * m ^ 2 := by
    have h := Nat.mul_le_mul_left d hm_le
    calc
      d * m * (m - 1) = d * (m * (m - 1)) := by ring
      _ ≤ d * (m * m) := h
      _ = d * m ^ 2 := by ring
  have h2 : r ≤ d * m ^ 2 + 2 := le_trans h1 (Nat.add_le_add_right hdm_le 2)
  have h3 : r - 2 ≤ d * m ^ 2 := by omega
  exact ⟨h1, h3⟩

/-- (5) `d = 1` specialization: Shoup's `m(m-1)+2 >= r`. -/
theorem shoup_specialization (r m : ℕ) (P : Fin m → F[X])
    (hdeg : ∀ i, (P i).natDegree ≤ 1) (xstar : F)
    (hwin : r ≤ 2 * (winningSet m P xstar).card) :
    m * (m - 1) + 2 ≥ r := by
  have h := (query_lower_bound r m 1 P hdeg xstar hwin).1
  simpa using h

end GGM
end ECDLP

section Concrete101

local instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- Concrete GGM instantiation at `r = 101`, `d = 5`, `m = 4`:
`2|W| <= 5*4*3 + 2 = 62 < 101`. -/
theorem ECDLP_GGM_concrete_101
    (P : Fin 4 → (ZMod 101)[X])
    (hdeg : ∀ i, (P i).natDegree ≤ 5) (xstar : ZMod 101) :
    2 * (ECDLP.GGM.winningSet 4 P xstar).card ≤ 62 ∧ (62 : ℕ) < 101 := by
  constructor
  · have h := ECDLP.GGM.winning_set_bound 4 5 P hdeg xstar
    norm_num at h ⊢
    exact h
  · norm_num

end Concrete101
