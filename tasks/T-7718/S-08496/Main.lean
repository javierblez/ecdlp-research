import Mathlib

namespace ECDLP.R981

open Finset

/-- Total accepting challenge count on one query slot. -/
def totalAcc {M : ℕ} (a : Fin M → ℕ) : ℕ :=
  ∑ x : Fin M, a x

/-- Number of ordered pairs of distinct accepting challenges on one slot. -/
def forkPairs {M : ℕ} (a : Fin M → ℕ) : ℕ :=
  ∑ x : Fin M, a x * (a x - 1)

/-- Sum of squared accepting counts on one slot. -/
def sumSq {M : ℕ} (a : Fin M → ℕ) : ℕ :=
  ∑ x : Fin M, (a x) ^ 2

/-- Total accepting count summed over all `q` query slots. -/
def slotTotal (q M : ℕ) (a : Fin q → Fin M → ℕ) : ℕ :=
  ∑ i : Fin q, totalAcc (a i)

/-- Total fork-pair count summed over all `q` query slots. -/
def forkTotal (q M : ℕ) (a : Fin q → Fin M → ℕ) : ℕ :=
  ∑ i : Fin q, forkPairs (a i)

/-- Acceptance probability `acc = S / (M*h)` in `ℚ`. -/
def acc (q M h : ℕ) (a : Fin q → Fin M → ℕ) : ℚ :=
  (slotTotal q M a : ℚ) / ((M : ℚ) * (h : ℚ))

/-- Forking probability `frk = F / (M*h^2)` in `ℚ`. -/
def frk (q M h : ℕ) (a : Fin q → Fin M → ℕ) : ℚ :=
  (forkTotal q M a : ℚ) / ((M : ℚ) * (h : ℚ) ^ 2)

lemma forkPairs_add_totalAcc {M : ℕ} (a : Fin M → ℕ) :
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

/-- Single-slot Bellare-Neven splitting bound (ECDLP.R981.H1). -/
theorem single_query_splitting {M : ℕ} (a : Fin M → ℕ) :
    (totalAcc a) ^ 2 ≤ M * forkPairs a + M * totalAcc a := by
  have hcs : (totalAcc a) ^ 2 ≤ M * sumSq a := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun x : Fin M => a x) (g := fun _ : Fin M => (1 : ℕ))
    have h1 : (∑ x : Fin M, a x * 1) = totalAcc a := by
      simp [totalAcc]
    have h2 : (∑ x : Fin M, (a x) ^ 2) = sumSq a := rfl
    have h3 : (∑ x : Fin M, (1 : ℕ) ^ 2) = M := by
      simp
    rw [h1, h2, h3] at h
    simpa [mul_comm] using h
  have hadd := forkPairs_add_totalAcc a
  have hmul : M * forkPairs a + M * totalAcc a = M * sumSq a := by
    rw [← Nat.mul_add, hadd]
  exact hmul ▸ hcs

/-- Per-slot sum: summing the single-slot splitting bounds over all `q` query
slots. -/
lemma sum_slot_squares_le {q M : ℕ} (a : Fin q → Fin M → ℕ) :
    (∑ i : Fin q, (totalAcc (a i)) ^ 2) ≤
      M * forkTotal q M a + M * slotTotal q M a := by
  calc
    (∑ i : Fin q, (totalAcc (a i)) ^ 2)
        ≤ ∑ i : Fin q, (M * forkPairs (a i) + M * totalAcc (a i)) := by
          apply Finset.sum_le_sum
          intro i _
          exact single_query_splitting (a i)
    _ = M * forkTotal q M a + M * slotTotal q M a := by
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          rfl

/-- Exact integer Bellare-Neven inequality `S^2 ≤ q*M*F + q*M*S`. -/
theorem H2_integer (q M h : ℕ) (_hq : 0 < q) (_hM : 0 < M) (_hh : 0 < h)
    (a : Fin q → Fin M → ℕ) :
    (slotTotal q M a) ^ 2 ≤
      q * M * forkTotal q M a + q * M * slotTotal q M a := by
  have hcs : (slotTotal q M a) ^ 2 ≤
      q * (∑ i : Fin q, (totalAcc (a i)) ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin q => totalAcc (a i))
    have hcard : (Finset.univ : Finset (Fin q)).card = q := by simp
    have hsum : (∑ i : Fin q, totalAcc (a i)) = slotTotal q M a := rfl
    have h' := h
    rw [hcard, hsum] at h'
    -- h' : slotTotal^2 <= sumSq * q; reorder
    simpa [mul_comm] using h' 
  have hper := sum_slot_squares_le (q := q) (M := M) a
  have hmid : q * (∑ i : Fin q, (totalAcc (a i)) ^ 2) ≤
      q * (M * forkTotal q M a + M * slotTotal q M a) :=
    Nat.mul_le_mul_left q hper
  have hfinal : q * (M * forkTotal q M a + M * slotTotal q M a) =
      q * M * forkTotal q M a + q * M * slotTotal q M a := by
    ring
  exact le_trans hcs (hfinal ▸ hmid)

/-- Exact rational Bellare-Neven probability bound
`acc * (acc/q - 1/h) ≤ frk` in `ℚ`. -/
theorem H2_rational (q M h : ℕ) (hq : 0 < q) (hM : 0 < M) (hh : 0 < h)
    (a : Fin q → Fin M → ℕ) :
    acc q M h a * (acc q M h a / (q : ℚ) - 1 / (h : ℚ)) ≤
      frk q M h a := by
  have hint := H2_integer q M h hq hM hh a
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hhpos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  let S : ℚ := (slotTotal q M a : ℚ)
  let F : ℚ := (forkTotal q M a : ℚ)
  have hintQ : S ^ 2 ≤ (q : ℚ) * (M : ℚ) * F + (q : ℚ) * (M : ℚ) * S := by
    dsimp [S, F]
    exact_mod_cast hint
  have hLHS : acc q M h a * (acc q M h a / (q : ℚ) - 1 / (h : ℚ)) =
      (S * (S - (M : ℚ) * (q : ℚ))) /
        ((M : ℚ) ^ 2 * (h : ℚ) ^ 2 * (q : ℚ)) := by
    dsimp [acc, S]
    field_simp [hqQ, hMQ, hhQ]
  have hRHS : frk q M h a = F / ((M : ℚ) * (h : ℚ) ^ 2) := by
    dsimp [frk, F]
  rw [hLHS, hRHS]
  rw [div_le_div_iff₀ (mul_pos (mul_pos (pow_pos hMpos 2) (pow_pos hhpos 2)) hqpos)
    (mul_pos hMpos (pow_pos hhpos 2))]
  have hkey : S ^ 2 - (M : ℚ) * (q : ℚ) * S ≤ (q : ℚ) * (M : ℚ) * F := by
    linarith [hintQ]
  have hmul := mul_le_mul_of_nonneg_right hkey
    (mul_nonneg (le_of_lt hMpos) (sq_nonneg (h : ℚ)))
  calc
    (S * (S - (M : ℚ) * (q : ℚ))) * ((M : ℚ) * (h : ℚ) ^ 2)
        = (S ^ 2 - (M : ℚ) * (q : ℚ) * S) * ((M : ℚ) * (h : ℚ) ^ 2) := by ring
    _ ≤ ((q : ℚ) * (M : ℚ) * F) * ((M : ℚ) * (h : ℚ) ^ 2) := hmul
    _ = F * ((M : ℚ) ^ 2 * (h : ℚ) ^ 2 * (q : ℚ)) := by ring

/-- Packaged ECDLP.R981.H2: both the exact integer inequality and the rational
probability inequality for arbitrary positive `q, M, h`. -/
theorem H2 (q M h : ℕ) (hq : 0 < q) (hM : 0 < M) (hh : 0 < h) :
    (∀ a : Fin q → Fin M → ℕ,
      (slotTotal q M a) ^ 2 ≤
        q * M * forkTotal q M a + q * M * slotTotal q M a) ∧
    (∀ a : Fin q → Fin M → ℕ,
      acc q M h a * (acc q M h a / (q : ℚ) - 1 / (h : ℚ)) ≤
        frk q M h a) :=
  ⟨fun a => H2_integer q M h hq hM hh a,
   fun a => H2_rational q M h hq hM hh a⟩

end ECDLP.R981
