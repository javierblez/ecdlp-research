/-
T-7717 (BellareNevenForking.1, reduction branch R981).

Single-query quantitative splitting lemma and exact variance-excess
characterization for any finite random-tape space `Fin N` and per-tape
accepting-challenge counts `a : Fin N → ℕ`.

Notation:
  totalAcc a  = ∑ x, a x
  forkPairs a = ∑ x, a x * (a x - 1)
  sumSq a     = ∑ x, (a x)^2

Main theorems:
  * variance_excess : exact variance-excess identity in ℤ.
  * splitting_bound : (totalAcc a)^2 ≤ N * forkPairs a + N * totalAcc a.
  * eq_iff_constant : equality in the bound iff a is constant on Fin N.
  * rat_splitting_bound : the Bellare-Neven single-query bound
      frk ≥ acc * (acc - 1/h)   for h > 0, N > 0.
  * forkPairs_eq_forkCard : forkPairs equals the cardinality of ordered
    distinct-challenge fork triples for an acceptance predicate
    `A : Fin N → Fin h → Bool`.
  * H1 : packaged conjunction of the three main integer statements.
-/

import Mathlib

namespace ECDLP.R981

open Finset

/-- Total number of accepting challenge values across all random tapes. -/
def totalAcc {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  ∑ x : Fin N, a x

/-- Number of ordered pairs of distinct accepting challenges on the same tape. -/
def forkPairs {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  ∑ x : Fin N, a x * (a x - 1)

/-- Sum of squared per-tape accepting counts. -/
def sumSq {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  ∑ x : Fin N, (a x) ^ 2

/-- `forkPairs` plus `totalAcc` equals `sumSq` (exact Nat identity). -/
lemma forkPairs_add_totalAcc {N : ℕ} (a : Fin N → ℕ) :
    forkPairs a + totalAcc a = sumSq a := by
  unfold forkPairs totalAcc sumSq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : a x with
  | zero => simp
  | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Variance-excess identity for an integer-valued profile `f` on `Fin N`. -/
lemma variance_identity_int {N : ℕ} (f : Fin N → ℤ) :
    (∑ x : Fin N, ∑ y : Fin N, (f x - f y) ^ 2)
      = 2 * ((N : ℤ) * (∑ x : Fin N, (f x) ^ 2)
              - (∑ x : Fin N, f x) ^ 2) := by
  let S : ℤ := ∑ x : Fin N, f x
  let Q : ℤ := ∑ x : Fin N, (f x) ^ 2
  have hinner : ∀ x : Fin N,
      (∑ y : Fin N, (f x - f y) ^ 2)
        = (N : ℤ) * (f x) ^ 2 + Q - 2 * f x * S := by
    intro x
    have h1 : (∑ y : Fin N, (f x - f y) ^ 2)
        = ∑ y : Fin N, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) := by
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc : (∑ y : Fin N, (f x) ^ 2) = (N : ℤ) * (f x) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ]
      simp [Fintype.card_fin]
    have hm : (∑ y : Fin N, 2 * f x * f y) = 2 * f x * S := by
      rw [← Finset.mul_sum]
    have hq : (∑ y : Fin N, (f y) ^ 2) = Q := rfl
    rw [hc, hm, hq]
    ring
  have houter : (∑ x : Fin N, ∑ y : Fin N, (f x - f y) ^ 2)
      = (∑ x : Fin N, ((N : ℤ) * (f x) ^ 2 + Q - 2 * f x * S)) := by
    apply Finset.sum_congr rfl
    intro x _
    exact hinner x
  rw [houter]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : (∑ x : Fin N, (N : ℤ) * (f x) ^ 2) = (N : ℤ) * Q := by
    rw [← Finset.mul_sum]
  have hQ : (∑ x : Fin N, Q) = (N : ℤ) * Q := by
    rw [Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_fin]
  have hB : (∑ x : Fin N, 2 * f x * S) = 2 * S * S := by
    have hstep : (∑ x : Fin N, 2 * f x * S) = (∑ x : Fin N, 2 * f x) * S := by
      rw [Finset.sum_mul]
    have h2 : (∑ x : Fin N, 2 * f x) = 2 * S := by
      rw [← Finset.mul_sum]
    rw [hstep, h2]
  rw [hA, hQ, hB]
  dsimp only [S, Q]
  ring

/-- Exact variance-excess identity for Nat-valued per-tape counts, in ℤ. -/
theorem variance_excess {N : ℕ} (a : Fin N → ℕ) :
    2 * ((N : ℤ) * (sumSq a : ℤ) - (totalAcc a : ℤ) ^ 2)
      = ∑ x : Fin N, ∑ y : Fin N, ((a x : ℤ) - (a y : ℤ)) ^ 2 := by
  have h := variance_identity_int (fun x : Fin N => (a x : ℤ))
  have hq : (∑ x : Fin N, (a x : ℤ) ^ 2) = (sumSq a : ℤ) := by
    unfold sumSq
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.cast_pow]
  have hs : (∑ x : Fin N, (a x : ℤ)) = (totalAcc a : ℤ) := by
    unfold totalAcc
    rw [Nat.cast_sum]
  rw [hq, hs] at h
  exact h.symm

/-- Integer quantitative splitting bound:
`(totalAcc a)^2 ≤ N * forkPairs a + N * totalAcc a`. -/
theorem splitting_bound {N : ℕ} (a : Fin N → ℕ) :
    (totalAcc a : ℤ) ^ 2
      ≤ (N : ℤ) * (forkPairs a : ℤ) + (N : ℤ) * (totalAcc a : ℤ) := by
  have hv := variance_excess a
  have hnonneg :
      (0 : ℤ) ≤ ∑ x : Fin N, ∑ y : Fin N, ((a x : ℤ) - (a y : ℤ)) ^ 2 := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    positivity
  have hkey : (0 : ℤ) ≤ (N : ℤ) * (sumSq a : ℤ) - (totalAcc a : ℤ) ^ 2 := by
    nlinarith [hv, hnonneg]
  have hfp : (sumSq a : ℤ) = (forkPairs a : ℤ) + (totalAcc a : ℤ) := by
    have hnat := congrArg (fun n : ℕ => (n : ℤ)) (forkPairs_add_totalAcc a)
    simpa [Nat.cast_add] using hnat.symm
  nlinarith [hkey, hfp]

/-- Equality in the quantitative splitting bound holds iff `a` is constant. -/
theorem eq_iff_constant {N : ℕ} (a : Fin N → ℕ) :
    ((totalAcc a : ℤ) ^ 2
        = (N : ℤ) * (forkPairs a : ℤ) + (N : ℤ) * (totalAcc a : ℤ))
      ↔ ∀ x y : Fin N, a x = a y := by
  have hv := variance_excess a
  have hfp : (sumSq a : ℤ) = (forkPairs a : ℤ) + (totalAcc a : ℤ) := by
    have hnat := congrArg (fun n : ℕ => (n : ℤ)) (forkPairs_add_totalAcc a)
    simpa [Nat.cast_add] using hnat.symm
  have htarget :
      ((totalAcc a : ℤ) ^ 2
          = (N : ℤ) * (forkPairs a : ℤ) + (N : ℤ) * (totalAcc a : ℤ))
        ↔ ((totalAcc a : ℤ) ^ 2 = (N : ℤ) * (sumSq a : ℤ)) := by
    rw [hfp]
    ring_nf
  have hsumzero :
      ((∑ x : Fin N, ∑ y : Fin N, ((a x : ℤ) - (a y : ℤ)) ^ 2) = 0)
        ↔ ((totalAcc a : ℤ) ^ 2 = (N : ℤ) * (sumSq a : ℤ)) := by
    constructor
    · intro hzero
      have : 2 * ((N : ℤ) * (sumSq a : ℤ) - (totalAcc a : ℤ) ^ 2) = 0 := by
        rw [hv, hzero]
      linarith
    · intro heq
      rw [← hv, heq]
      ring
  have hzero_iff :
      ((∑ x : Fin N, ∑ y : Fin N, ((a x : ℤ) - (a y : ℤ)) ^ 2) = 0)
        ↔ ∀ x y : Fin N, a x = a y := by
    constructor
    · intro hzero x y
      have hinner_nonneg :
          ∀ u ∈ (Finset.univ : Finset (Fin N)),
            (0 : ℤ) ≤ ∑ v : Fin N, ((a u : ℤ) - (a v : ℤ)) ^ 2 := by
        intro u _
        apply Finset.sum_nonneg
        intro v _
        positivity
      have hx := (Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg).mp hzero x
        (Finset.mem_univ x)
      have hterm_nonneg :
          ∀ v ∈ (Finset.univ : Finset (Fin N)),
            (0 : ℤ) ≤ ((a x : ℤ) - (a v : ℤ)) ^ 2 := by
        intro v _
        positivity
      have hxy := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hx y
        (Finset.mem_univ y)
      have hsub : (a x : ℤ) - (a y : ℤ) = 0 := by
        have h2 := sq_eq_zero_iff.mp hxy
        simpa using h2
      have hcast : (a x : ℤ) = (a y : ℤ) := sub_eq_zero.mp hsub
      exact_mod_cast hcast
    · intro hconst
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      rw [hconst x y]
      ring
  exact htarget.trans (hsumzero.symm.trans hzero_iff)

/-- Normalized acceptance probability `acc = totalAcc / (N * h)`. -/
noncomputable def acc {N : ℕ} (h : ℕ) (a : Fin N → ℕ) : ℚ :=
  (totalAcc a : ℚ) / ((N : ℚ) * (h : ℚ))

/-- Normalized forking probability `frk = forkPairs / (N * h^2)`. -/
noncomputable def frk {N : ℕ} (h : ℕ) (a : Fin N → ℕ) : ℚ :=
  (forkPairs a : ℚ) / ((N : ℚ) * (h : ℚ) ^ 2)

/-- Bellare-Neven single-query bound:
for `h > 0`, `frk ≥ acc * (acc - 1/h)`. -/
theorem rat_splitting_bound {N h : ℕ} (hN : 0 < N) (hh : 0 < h)
    (a : Fin N → ℕ) :
    acc h a * (acc h a - 1 / (h : ℚ)) ≤ frk h a := by
  have hint := splitting_bound a
  have hq : (totalAcc a : ℚ) ^ 2
      ≤ (N : ℚ) * (forkPairs a : ℚ) + (N : ℚ) * (totalAcc a : ℚ) := by
    exact_mod_cast hint
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hhq : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNq
  have hhne : (h : ℚ) ≠ 0 := ne_of_gt hhq
  unfold acc frk
  field_simp [hNne, hhne]
  nlinarith [hq]

/-- Number of accepting challenges on tape `x` for acceptance predicate `A`. -/
def acceptCount {N h : ℕ} (A : Fin N → Fin h → Bool) (x : Fin N) : ℕ :=
  (Finset.univ.filter (fun c : Fin h => A x c = true)).card

/-- Cardinality of ordered distinct-challenge fork triples
`{(x, c1, c2) : A x c1, A x c2, c1 ≠ c2}`. -/
def forkCard {N h : ℕ} (A : Fin N → Fin h → Bool) : ℕ :=
  (Finset.univ.filter (fun t : Fin N × Fin h × Fin h =>
    A t.1 t.2.1 = true ∧ A t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)).card

/-- `forkPairs` of the per-tape accepting counts equals the cardinality of
ordered distinct-challenge fork triples. -/
theorem forkPairs_eq_forkCard {N h : ℕ} (A : Fin N → Fin h → Bool) :
    forkPairs (fun x => acceptCount A x) = forkCard A := by
  let s : Finset (Fin N × Fin h × Fin h) :=
    Finset.univ.filter (fun t : Fin N × Fin h × Fin h =>
      A t.1 t.2.1 = true ∧ A t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)
  have hs : forkCard A = s.card := rfl
  rw [hs]
  have hfib :
      s.card = ∑ x : Fin N, (s.filter (fun t => t.1 = x)).card := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := s) (t := (Finset.univ : Finset (Fin N)))
      (f := fun t : Fin N × Fin h × Fin h => t.1)
      (by intro t _; simp)
    simpa using this
  rw [hfib]
  unfold forkPairs
  apply Finset.sum_congr rfl
  intro x _
  let Sx : Finset (Fin h) :=
    Finset.univ.filter (fun c : Fin h => A x c = true)
  have hfiber :
      (s.filter (fun t => t.1 = x))
        = (Sx.offDiag).image
            (fun p : Fin h × Fin h => ((x, p.1, p.2) : Fin N × Fin h × Fin h)) := by
    ext t
    rcases t with ⟨y, c1, c2⟩
    constructor
    · intro ht
      have ht' := Finset.mem_filter.mp ht
      have hyx : y = x := ht'.2
      subst y
      have hmem := ht'.1
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine Finset.mem_image.mpr ⟨(c1, c2), ?_, rfl⟩
      have hc1 : A x c1 = true := hmem.1
      have hc2 : A x c2 = true := hmem.2.1
      have hne : c1 ≠ c2 := hmem.2.2
      rw [Finset.mem_offDiag]
      refine ⟨?_, ?_, hne⟩
      · simpa [Sx] using hc1
      · simpa [Sx] using hc2
    · intro ht
      simp only [Finset.mem_image] at ht
      rcases ht with ⟨p, hp, hpeq⟩
      rcases p with ⟨p1, p2⟩
      simp only [Prod.mk.injEq] at hpeq
      rcases hpeq with ⟨hxy, hp1, hp2⟩
      subst y
      subst p1
      subst p2
      have hmem : (x, c1, c2) ∈ s := by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp' := hp
        simp only [Sx, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp'
        simpa using hp'
      exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
  rw [hfiber]
  have hinj : Function.Injective (fun p : Fin h × Fin h =>
      ((x, p.1, p.2) : Fin N × Fin h × Fin h)) := by
    intro p q hpq
    have h1 : p.1 = q.1 := by
      have := congrArg (fun u : Fin N × Fin h × Fin h => u.2.1) hpq
      simpa using this
    have h2 : p.2 = q.2 := by
      have := congrArg (fun u : Fin N × Fin h × Fin h => u.2.2) hpq
      simpa using this
    exact Prod.ext h1 h2
  rw [Finset.card_image_of_injective _ hinj]
  change Sx.card * (Sx.card - 1) = (Sx.offDiag).card
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib]
  simp

/-- Packaged statement `ECDLP.R981.H1`. -/
theorem H1 {N : ℕ} (a : Fin N → ℕ) :
    (2 * ((N : ℤ) * (sumSq a : ℤ) - (totalAcc a : ℤ) ^ 2)
        = ∑ x : Fin N, ∑ y : Fin N, ((a x : ℤ) - (a y : ℤ)) ^ 2)
    ∧ ((totalAcc a : ℤ) ^ 2
        ≤ (N : ℤ) * (forkPairs a : ℤ) + (N : ℤ) * (totalAcc a : ℤ))
    ∧ (((totalAcc a : ℤ) ^ 2
          = (N : ℤ) * (forkPairs a : ℤ) + (N : ℤ) * (totalAcc a : ℤ))
        ↔ ∀ x y : Fin N, a x = a y) :=
  ⟨variance_excess a, splitting_bound a, eq_iff_constant a⟩

end ECDLP.R981
