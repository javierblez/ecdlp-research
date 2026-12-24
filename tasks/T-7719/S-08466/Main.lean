import Mathlib

namespace ECDLP.R981

open scoped BigOperators

/-- Total number of accepting challenge responses across all tapes in one slot. -/
def totalAcc {M : ℕ} (a : Fin M → ℕ) : ℕ :=
  ∑ x : Fin M, a x

/-- Ordered pairs of distinct accepting challenges on the same tape. -/
def forkPairs {M : ℕ} (a : Fin M → ℕ) : ℕ :=
  ∑ x : Fin M, a x * (a x - 1)

/-- Sum of accepting counts over all `q` query slots and `M` tapes. -/
def slotTotal (q M : ℕ) (a : Fin q → Fin M → ℕ) : ℕ :=
  ∑ i : Fin q, totalAcc (a i)

/-- Sum of fork-pair counts over all `q` query slots and `M` tapes. -/
def forkTotal (q M : ℕ) (a : Fin q → Fin M → ℕ) : ℕ :=
  ∑ i : Fin q, forkPairs (a i)

/-- Acceptance probability `acc = S / (M * h)` in the finite Bellare-Neven model. -/
def acc (q M h : ℕ) (a : Fin q → Fin M → ℕ) : ℚ :=
  (slotTotal q M a : ℚ) / ((M : ℚ) * (h : ℚ))

/-- Forking probability `frk = F / (M * h^2)` in the finite Bellare-Neven model. -/
def frk (q M h : ℕ) (a : Fin q → Fin M → ℕ) : ℚ :=
  (forkTotal q M a : ℚ) / ((M : ℚ) * (h : ℚ) ^ 2)

lemma totalAcc_const {M c : ℕ} :
    totalAcc (fun _ : Fin M => c) = M * c := by
  simp [totalAcc, Finset.sum_const]

lemma forkPairs_const {M c : ℕ} :
    forkPairs (fun _ : Fin M => c) = M * (c * (c - 1)) := by
  simp [forkPairs, Finset.sum_const]

lemma totalAcc_of_eq_const {M : ℕ} {a : Fin M → ℕ} {c : ℕ}
    (h : ∀ x, a x = c) : totalAcc a = M * c := by
  have ha : a = fun _ : Fin M => c := funext h
  rw [ha]
  exact totalAcc_const

lemma forkPairs_of_eq_const {M : ℕ} {a : Fin M → ℕ} {c : ℕ}
    (h : ∀ x, a x = c) : forkPairs a = M * (c * (c - 1)) := by
  have ha : a = fun _ : Fin M => c := funext h
  rw [ha]
  exact forkPairs_const

lemma slotTotal_of_uniform (q M c : ℕ) (a : Fin q → Fin M → ℕ)
    (ha : ∀ i x, a i x = c) :
    slotTotal q M a = q * (M * c) := by
  unfold slotTotal
  have hconst : ∀ i : Fin q, totalAcc (a i) = M * c := by
    intro i
    exact totalAcc_of_eq_const (ha i)
  simp [hconst, Finset.sum_const]

lemma forkTotal_of_uniform (q M c : ℕ) (a : Fin q → Fin M → ℕ)
    (ha : ∀ i x, a i x = c) :
    forkTotal q M a = q * (M * (c * (c - 1))) := by
  unfold forkTotal
  have hconst : ∀ i : Fin q, forkPairs (a i) = M * (c * (c - 1)) := by
    intro i
    exact forkPairs_of_eq_const (ha i)
  simp [hconst, Finset.sum_const]

lemma acc_of_uniform (q M h c : ℕ) (hM : 0 < M) (hh : 0 < h)
    (a : Fin q → Fin M → ℕ) (ha : ∀ i x, a i x = c) :
    acc q M h a = (q : ℚ) * (c : ℚ) / (h : ℚ) := by
  have hS : slotTotal q M a = q * (M * c) := slotTotal_of_uniform q M c a ha
  have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  unfold acc
  rw [hS]
  push_cast
  field_simp [hMQ, hhQ]

lemma frk_of_uniform (q M h c : ℕ) (hM : 0 < M) (hh : 0 < h) (hc : 1 ≤ c)
    (a : Fin q → Fin M → ℕ) (ha : ∀ i x, a i x = c) :
    frk q M h a = (q : ℚ) * (c : ℚ) * ((c : ℚ) - 1) / (h : ℚ) ^ 2 := by
  have hF : forkTotal q M a = q * (M * (c * (c - 1))) :=
    forkTotal_of_uniform q M c a ha
  have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  have hcast : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by
    rw [Nat.cast_sub hc, Nat.cast_one]
  unfold frk
  rw [hF]
  push_cast
  rw [hcast]
  field_simp [hMQ, hhQ]

/-- Exact attainment of the Bellare-Neven bound for uniform per-slot counts:
`frk = acc * (acc / q - 1 / h)`. This also covers `c = 0`. -/
theorem H3_attainment (q M h c : ℕ) (hq : 0 < q) (hM : 0 < M) (hh : 0 < h)
    (a : Fin q → Fin M → ℕ) (ha : ∀ i x, a i x = c) :
    frk q M h a = acc q M h a * (acc q M h a / (q : ℚ) - 1 / (h : ℚ)) := by
  by_cases hc0 : c = 0
  · subst c
    have ha0 : ∀ i x, a i x = 0 := ha
    have hS : slotTotal q M a = 0 := by
      unfold slotTotal
      have hz : ∀ i : Fin q, totalAcc (a i) = 0 := by
        intro i
        have : (a i) = fun _ : Fin M => (0 : ℕ) := funext (ha0 i)
        rw [this]
        simp [totalAcc]
      simp [hz]
    have hF : forkTotal q M a = 0 := by
      unfold forkTotal
      have hz : ∀ i : Fin q, forkPairs (a i) = 0 := by
        intro i
        have : (a i) = fun _ : Fin M => (0 : ℕ) := funext (ha0 i)
        rw [this]
        simp [forkPairs]
      simp [hz]
    unfold acc frk
    rw [hS, hF]
    simp
  · have hc1 : 1 ≤ c := by omega
    have hacc := acc_of_uniform q M h c hM hh a ha
    have hfrk := frk_of_uniform q M h c hM hh hc1 a ha
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
    rw [hfrk, hacc]
    field_simp [hqQ, hhQ]

/-- Exact non-tightness loss gap for uniform counts when `q >= 2` and `c >= 1`. -/
theorem H3_gap (q M h c : ℕ) (hq : 0 < q) (hM : 0 < M) (hh : 0 < h)
    (_hq2 : 2 ≤ q) (hc1 : 1 ≤ c)
    (a : Fin q → Fin M → ℕ) (ha : ∀ i x, a i x = c) :
    acc q M h a * (acc q M h a - 1 / (h : ℚ)) - frk q M h a =
      (acc q M h a) ^ 2 * (1 - 1 / (q : ℚ)) := by
  have hacc := acc_of_uniform q M h c hM hh a ha
  have hfrk := frk_of_uniform q M h c hM hh hc1 a ha
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  rw [hacc, hfrk]
  field_simp [hqQ, hhQ]
  ring

/-- Strict non-tightness for uniform counts when `q >= 2` and `c >= 1`:
`frk < acc * (acc - 1 / h)`. -/
theorem H3_strict (q M h c : ℕ) (hq : 0 < q) (hM : 0 < M) (hh : 0 < h)
    (hq2 : 2 ≤ q) (hc1 : 1 ≤ c)
    (a : Fin q → Fin M → ℕ) (ha : ∀ i x, a i x = c) :
    frk q M h a < acc q M h a * (acc q M h a - 1 / (h : ℚ)) := by
  have hgap := H3_gap q M h c hq hM hh hq2 hc1 a ha
  have hqQpos : (0 : ℚ) < q := by exact_mod_cast hq
  have hcQpos : (0 : ℚ) < c := by exact_mod_cast hc1
  have hhQpos : (0 : ℚ) < h := by exact_mod_cast hh
  have hacc_eq := acc_of_uniform q M h c hM hh a ha
  have hacc_pos : 0 < acc q M h a := by
    rw [hacc_eq]
    positivity
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hfactor : 0 < 1 - 1 / (q : ℚ) := by
    have hdiv : (1 : ℚ) / (q : ℚ) < 1 := by
      rw [div_lt_one hqQpos]
      exact hq1
    linarith
  have hgap_pos : 0 < acc q M h a * (acc q M h a - 1 / (h : ℚ)) - frk q M h a := by
    rw [hgap]
    exact mul_pos (pow_pos hacc_pos 2) hfactor
  linarith

/-- Packaged `ECDLP.R981.H3`: exact uniform attainment, exact positive loss gap for
`q >= 2, c >= 1`, and strict non-tightness of the naive fork bound. -/
theorem H3 (q M h c : ℕ) (hq : 0 < q) (hM : 0 < M) (hh : 0 < h)
    (a : Fin q → Fin M → ℕ) (ha : ∀ i x, a i x = c) :
    (frk q M h a = acc q M h a * (acc q M h a / (q : ℚ) - 1 / (h : ℚ))) ∧
    (2 ≤ q → 1 ≤ c →
      acc q M h a * (acc q M h a - 1 / (h : ℚ)) - frk q M h a =
        (acc q M h a) ^ 2 * (1 - 1 / (q : ℚ))) ∧
    (2 ≤ q → 1 ≤ c →
      frk q M h a < acc q M h a * (acc q M h a - 1 / (h : ℚ))) := by
  refine ⟨H3_attainment q M h c hq hM hh a ha, ?_, ?_⟩
  · intro hq2 hc1
    exact H3_gap q M h c hq hM hh hq2 hc1 a ha
  · intro hq2 hc1
    exact H3_strict q M h c hq hM hh hq2 hc1 a ha

end ECDLP.R981
