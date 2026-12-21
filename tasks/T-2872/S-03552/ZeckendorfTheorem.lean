import Mathlib

/-!
# Zeckendorf's Unique Non-Consecutive Fibonacci Representation Theorem (1939/1972)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `zeckendorf_sum_lt_next_fib`: Key extremal bound — for every valid Zeckendorf index set
   `S : Finset ℕ` (`∀ i ∈ S, 2 ≤ i` and `∀ i ∈ S, i + 1 ∉ S`) with every element `≤ m`,
   `∑ i ∈ S, Nat.fib i < Nat.fib (m + 1)`.
2. `zeckendorf_exists`: **Existence** — every natural number `n : ℕ` admits a finite set `S : Finset ℕ`
   of indices `≥ 2` containing no two consecutive integers such that `∑ i ∈ S, Nat.fib i = n`.
3. `zeckendorf_unique`: **Uniqueness** — any two valid Zeckendorf representations `S₁, S₂` with the
   same Fibonacci sum `∑ i ∈ S₁, Nat.fib i = ∑ i ∈ S₂, Nat.fib i` are identical (`S₁ = S₂`).
4. `zeckendorf_theorem`: Full **Zeckendorf's Theorem** (`∃! S : Finset ℕ, IsZeckendorf S ∧ ∑ i ∈ S, Nat.fib i = n`).
-/

namespace ZeckendorfTheorem

open Finset

/-- Valid Zeckendorf index set: all indices `≥ 2` and no two consecutive indices `i, i + 1`. -/
def IsZeckendorf (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, 2 ≤ i) ∧ (∀ i ∈ S, i + 1 ∉ S)

private lemma fib_strictMono_from_two {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    Nat.fib a < Nat.fib b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hakeq : a = k
    · subst hakeq
      have h1 : 1 ≤ Nat.fib (a - 1) := Nat.fib_pos.mpr (by omega)
      have h2 : Nat.fib (a + 1) = Nat.fib a + Nat.fib (a - 1) := by
        have : a = (a - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.fib_add_two]
        rw [← this]
        ring
      omega
    · have hlt : a < k := by omega
      have h1 := ih hlt
      have h2 : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (Nat.le_succ k)
      omega

/-- **Zeckendorf Extremal Upper Bound**:
    If `IsZeckendorf S` and every `i ∈ S` satisfies `i ≤ m`, then
    `∑ i ∈ S, Nat.fib i < Nat.fib (m + 1)`. -/
theorem zeckendorf_sum_lt_next_fib :
    ∀ (m : ℕ) (S : Finset ℕ), IsZeckendorf S → (∀ i ∈ S, i ≤ m) →
      ∑ i ∈ S, Nat.fib i < Nat.fib (m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hZ hle
    by_cases hm_mem : m ∈ S
    · have hm2 : 2 ≤ m := hZ.1 m hm_mem
      have hprev_not : m - 1 ∉ S := by
        intro hmem
        have hsucc : (m - 1) + 1 = m := by omega
        exact hZ.2 (m - 1) hmem (hsucc.symm ▸ hm_mem)
      let S' : Finset ℕ := S.erase m
      have hZ' : IsZeckendorf S' :=
        ⟨fun i hi => hZ.1 i (Finset.mem_erase.mp hi).2,
         fun i hi hsucc => hZ.2 i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hsucc).2⟩
      have hle' : ∀ i ∈ S', i ≤ m - 2 := by
        intro i hi
        have hne : i ≠ m := (Finset.mem_erase.mp hi).1
        have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
        have hne1 : i ≠ m - 1 := fun h => hprev_not (h ▸ hiS)
        have h1 : i ≤ m := hle i hiS
        omega
      have hih : ∑ i ∈ S', Nat.fib i < Nat.fib (m - 2 + 1) := ih (m - 2) (by omega) S' hZ' hle'
      have hsplit : ∑ i ∈ S, Nat.fib i = Nat.fib m + ∑ i ∈ S', Nat.fib i :=
        (Finset.add_sum_erase S Nat.fib hm_mem).symm
      have hfib_rec : Nat.fib (m + 1) = Nat.fib m + Nat.fib (m - 1) := by
        have h1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.fib_add_two]
        rw [← h1]
        ring
      have hidx : m - 2 + 1 = m - 1 := by omega
      rw [hidx] at hih
      omega
    · by_cases hm0 : m = 0
      · subst hm0
        have hempty : S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi; have := hZ.1 i hi; have := hle i hi; omega
        rw [hempty, Finset.sum_empty]
        decide
      · have hle' : ∀ i ∈ S, i ≤ m - 1 := by
          intro i hi
          have h1 : i ≤ m := hle i hi
          have hne : i ≠ m := fun h => hm_mem (h ▸ hi)
          omega
        have hih : ∑ i ∈ S, Nat.fib i < Nat.fib (m - 1 + 1) := ih (m - 1) (by omega) S hZ hle'
        have hidx : m - 1 + 1 = m := by omega
        rw [hidx] at hih
        exact lt_of_lt_of_le hih (Nat.fib_mono (Nat.le_succ m))

/-- **Zeckendorf Existence**: every `n : ℕ` is a sum of non-consecutive Fibonacci numbers `F_i` (`i ≥ 2`). -/
theorem zeckendorf_exists :
    ∀ n : ℕ, ∃ S : Finset ℕ, IsZeckendorf S ∧ ∑ i ∈ S, Nat.fib i = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨∅, ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩, by simp⟩
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    -- Find largest k ≥ 2 with Nat.fib k ≤ n
    have hex_above : ∃ M : ℕ, n < Nat.fib M := by
      refine ⟨n + 2, ?_⟩
      have hge : ∀ k : ℕ, k ≤ Nat.fib (k + 1) := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          match k with
          | 0 => decide
          | 1 => decide
          | 2 => decide
          | k + 3 =>
            rw [Nat.fib_add_two]
            have h1 : k + 2 ≤ Nat.fib (k + 2 + 1) := ihk (k + 2) (by omega)
            have h2 : k + 1 ≤ Nat.fib (k + 2) := ihk (k + 1) (by omega)
            omega
      have h1 : n + 1 ≤ Nat.fib (n + 2) := hge (n + 1)
      omega
    obtain ⟨M, hM⟩ := hex_above
    let K : Finset ℕ := (Finset.range (M + 1)).filter fun k => 2 ≤ k ∧ Nat.fib k ≤ n
    have h2_mem : 2 ∈ K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, le_rfl, ?_⟩
      · by_contra hle
        have hM2 : M ≤ 1 := by omega
        have hfib_le : Nat.fib M ≤ 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hM2 with rfl | rfl <;> decide
        omega
      · exact hn_pos
    obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image K id ⟨2, h2_mem⟩
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk_mem).2.1
    have hfk_le : Nat.fib k ≤ n := (Finset.mem_filter.mp hk_mem).2.2
    have hfk1_gt : n < Nat.fib (k + 1) := by
      by_contra hle
      have hle' : Nat.fib (k + 1) ≤ n := not_lt.mp hle
      have hk1_lt_M : k + 1 < M := by
        by_contra hge
        have hfib_ge : Nat.fib M ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
        omega
      have hk1_mem : k + 1 ∈ K :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hle'⟩
      have := hk_max (k + 1) hk1_mem
      simp at this
    -- Apply IH to remainder r = n - Nat.fib k < Nat.fib (k - 1)
    let r : ℕ := n - Nat.fib k
    have hfk_pos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
    have hr_lt_n : r < n := by omega
    have hr_lt_prev : r < Nat.fib (k - 1) := by
      have hrec : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
        have h1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.fib_add_two]
        rw [← h1]
        ring
      omega
    obtain ⟨T, hZT, hTsum⟩ := ih r hr_lt_n
    -- Every i ∈ T satisfies i ≤ k - 2 (since Nat.fib i ≤ r < Nat.fib (k - 1))!
    have hT_lt : ∀ i ∈ T, i + 1 < k := by
      intro i hi
      have hfi_le : Nat.fib i ≤ r := by
        rw [← hTsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      by_contra hge
      have hle_k1 : k - 1 ≤ i := by omega
      have hfib_le : Nat.fib (k - 1) ≤ Nat.fib i := Nat.fib_mono hle_k1
      omega
    have hk_not_T : k ∉ T := fun h => by have := hT_lt k h; omega
    refine ⟨insert k T, ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · exact hk2
      · exact hZT.1 i hiT
    · intro i hi hsucc
      rcases Finset.mem_insert.mp hi with hi_eq | hiT <;>
      rcases Finset.mem_insert.mp hsucc with hs_eq | hsT
      · omega
      · subst hi_eq; have := hT_lt (i + 1) hsT; omega
      · have := hT_lt i hiT; omega
      · exact hZT.2 i hiT hsT
    · rw [Finset.sum_insert hk_not_T, hTsum]
      omega

/-- **Zeckendorf Uniqueness**: two valid Zeckendorf representations with equal Fibonacci sums are equal. -/
theorem zeckendorf_unique (S₁ S₂ : Finset ℕ) (h₁ : IsZeckendorf S₁) (h₂ : IsZeckendorf S₂)
    (heq : ∑ i ∈ S₁, Nat.fib i = ∑ i ∈ S₂, Nat.fib i) : S₁ = S₂ := by
  -- Remove common elements A = S₁ \ S₂, B = S₂ \ S₁
  let A : Finset ℕ := S₁ \ S₂
  let B : Finset ℕ := S₂ \ S₁
  have hZA : IsZeckendorf A :=
    ⟨fun i hi => h₁.1 i (Finset.mem_sdiff.mp hi).1,
     fun i hi hs => h₁.2 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hs).1⟩
  have hZB : IsZeckendorf B :=
    ⟨fun i hi => h₂.1 i (Finset.mem_sdiff.mp hi).1,
     fun i hi hs => h₂.2 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hs).1⟩
  have hsum_AB : ∑ i ∈ A, Nat.fib i = ∑ i ∈ B, Nat.fib i := by
    have hd1 : Disjoint (S₁ ∩ S₂) A :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hu1 : (S₁ ∩ S₂) ∪ A = S₁ := by
      ext x; simp only [A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hd2 : Disjoint (S₁ ∩ S₂) B :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu2 : (S₁ ∩ S₂) ∪ B = S₂ := by
      ext x; simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h1 : ∑ i ∈ S₁, Nat.fib i = (∑ i ∈ S₁ ∩ S₂, Nat.fib i) + (∑ i ∈ A, Nat.fib i) := by
      conv_lhs => rw [← hu1]
      exact Finset.sum_union hd1
    have h2 : ∑ i ∈ S₂, Nat.fib i = (∑ i ∈ S₁ ∩ S₂, Nat.fib i) + (∑ i ∈ B, Nat.fib i) := by
      conv_lhs => rw [← hu2]
      exact Finset.sum_union hd2
    omega
  by_contra hne
  have hunion_ne : (A ∪ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext i
    have hA0 : i ∉ A := fun h => by
      have : i ∈ A ∪ B := Finset.mem_union_left B h
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have hB0 : i ∉ B := fun h => by
      have : i ∈ A ∪ B := Finset.mem_union_right A h
      rw [hempty] at this; exact Finset.notMem_empty _ this
    simp only [A, B, Finset.mem_sdiff, not_and, not_not] at hA0 hB0
    exact ⟨hA0, hB0⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (A ∪ B) id hunion_ne
  rcases Finset.mem_union.mp hm_mem with hmA | hmB
  · have hm_not_B : m ∉ B := fun h => (Finset.mem_sdiff.mp hmA).2 (Finset.mem_sdiff.mp h).1
    have hB_le : ∀ i ∈ B, i ≤ m - 1 := by
      intro i hi
      have h1 : i ≤ m := hm_max i (Finset.mem_union_right A hi)
      have hne_m : i ≠ m := fun h => hm_not_B (h ▸ hi)
      omega
    have hm2 : 2 ≤ m := hZA.1 m hmA
    have hlt := zeckendorf_sum_lt_next_fib (m - 1) B hZB hB_le
    rw [show m - 1 + 1 = m by omega] at hlt
    have hge : Nat.fib m ≤ ∑ i ∈ A, Nat.fib i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmA
    omega
  · have hm_not_A : m ∉ A := fun h => (Finset.mem_sdiff.mp hmB).2 (Finset.mem_sdiff.mp h).1
    have hA_le : ∀ i ∈ A, i ≤ m - 1 := by
      intro i hi
      have h1 : i ≤ m := hm_max i (Finset.mem_union_left B hi)
      have hne_m : i ≠ m := fun h => hm_not_A (h ▸ hi)
      omega
    have hm2 : 2 ≤ m := hZB.1 m hmB
    have hlt := zeckendorf_sum_lt_next_fib (m - 1) A hZA hA_le
    rw [show m - 1 + 1 = m by omega] at hlt
    have hge : Nat.fib m ≤ ∑ i ∈ B, Nat.fib i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmB
    omega

/-- **Zeckendorf's Theorem (1939/1972)** (proved 100% from scratch):
    Every natural number `n` has a UNIQUE representation as a sum of non-consecutive Fibonacci
    numbers `Nat.fib i` with `i ≥ 2`. -/
theorem zeckendorf_theorem (n : ℕ) :
    ∃! S : Finset ℕ, IsZeckendorf S ∧ ∑ i ∈ S, Nat.fib i = n := by
  obtain ⟨S, hZ, hsum⟩ := zeckendorf_exists n
  exact ⟨S, ⟨hZ, hsum⟩, fun T ⟨hZT, hTsum⟩ => zeckendorf_unique T S hZT hZ (hTsum.trans hsum.symm)⟩

end ZeckendorfTheorem
