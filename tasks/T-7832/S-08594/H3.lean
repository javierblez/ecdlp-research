import Mathlib

namespace LowWeightMITMBarrier

open Finset

section CentralBinomial

/-- Central-binomial lower bound: `2^(2k) ≤ (2k+1) C(2k,k)` for all `k`. -/
theorem central_binom_lower (k : ℕ) :
    2 ^ (2 * k) ≤ (2 * k + 1) * Nat.choose (2 * k) k := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rwa [h4] at h

/-- Consequence for central-weight Stinson MITM work:
`2*k * C(2k,k) * (2k+1) ≥ 2k * 2^(2k)`. -/
theorem central_mitm_work_lower (k : ℕ) :
    2 * k * (2 ^ (2 * k)) ≤ 2 * k * ((2 * k + 1) * Nat.choose (2 * k) k) := by
  exact Nat.mul_le_mul_left (2 * k) (central_binom_lower k)

end CentralBinomial

section VarianceAndTail

/-- Exact finite variance identity over the powerset of any finite set `s`:
`∑_{t ⊆ s} (2|t| - |s|)^2 = |s| 2^{|s|}` in `ℤ`. -/
theorem powerset_sq_deviation_sum {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ t ∈ s.powerset,
        (2 * (t.card : ℤ) - (s.card : ℤ)) ^ 2) =
      (s.card : ℤ) * 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      rw [Finset.sum_powerset_insert ha, hcard]
      have hcombine :
          (∑ t ∈ s.powerset,
              (2 * (t.card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2) +
            (∑ t ∈ s.powerset,
              (2 * ((insert a t).card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2) =
          ∑ t ∈ s.powerset,
            ((2 * (t.card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2 +
              (2 * ((insert a t).card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2) := by
        rw [Finset.sum_add_distrib]
      rw [hcombine]
      have hterm : ∀ t ∈ s.powerset,
          (2 * (t.card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2 +
            (2 * ((insert a t).card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2 =
          2 * (2 * (t.card : ℤ) - (s.card : ℤ)) ^ 2 + 2 := by
        intro t ht
        have hsub : t ⊆ s := Finset.mem_powerset.mp ht
        have hat : a ∉ t := fun hmem => ha (hsub hmem)
        have htc : ((insert a t).card : ℤ) = (t.card : ℤ) + 1 := by
          exact_mod_cast (Finset.card_insert_of_notMem hat)
        rw [htc]
        push_cast
        ring
      calc
        (∑ t ∈ s.powerset,
            ((2 * (t.card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2 +
              (2 * ((insert a t).card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2))
            = ∑ t ∈ s.powerset,
                (2 * (2 * (t.card : ℤ) - (s.card : ℤ)) ^ 2 + 2) := by
                exact Finset.sum_congr rfl hterm
        _ = 2 * (∑ t ∈ s.powerset,
              (2 * (t.card : ℤ) - (s.card : ℤ)) ^ 2) +
            2 * (s.powerset.card : ℤ) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const]
                simp [mul_comm]
        _ = 2 * ((s.card : ℤ) * 2 ^ s.card) +
            2 * ((2 ^ s.card : ℕ) : ℤ) := by
                rw [ih, Finset.card_powerset]
        _ = ((s.card + 1 : ℕ) : ℤ) * 2 ^ (s.card + 1) := by
                push_cast
                rw [pow_succ]
                ring

/-- Exact variance identity over all subsets of `Fin n`. -/
theorem variance_identity (n : ℕ) :
    (∑ S : Finset (Fin n),
        (2 * (S.card : ℤ) - (n : ℤ)) ^ 2) = (n : ℤ) * 2 ^ n := by
  have h := powerset_sq_deviation_sum (Finset.univ : Finset (Fin n))
  simpa [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] using h

/-- Exact Chebyshev tail bound for the Hamming-weight deviation:
for all `n, d : ℕ`,
`d^2 * #{S : Finset (Fin n) | d ≤ |2|S| - n|} ≤ n * 2^n`. -/
theorem chebyshev_tail_bound (n d : ℕ) :
    d ^ 2 * (Finset.univ.filter (fun S : Finset (Fin n) =>
        d ≤ |2 * (S.card : ℤ) - (n : ℤ)|)).card ≤ n * 2 ^ n := by
  classical
  set F := Finset.univ.filter (fun S : Finset (Fin n) =>
    d ≤ |2 * (S.card : ℤ) - (n : ℤ)|) with hF
  have hFsub : F ⊆ (Finset.univ : Finset (Finset (Fin n))) := Finset.subset_univ _
  have hterm : ∀ S ∈ F,
      (d : ℤ) ^ 2 ≤ (2 * (S.card : ℤ) - (n : ℤ)) ^ 2 := by
    intro S hS
    have hd : d ≤ |2 * (S.card : ℤ) - (n : ℤ)| := (Finset.mem_filter.mp hS).2
    have hd2 : (d : ℤ) ^ 2 ≤ |2 * (S.card : ℤ) - (n : ℤ)| ^ 2 := by
      have : (0 : ℤ) ≤ d := by positivity
      exact pow_le_pow_left₀ this hd 2
    simpa [sq_abs] using hd2
  have hsumF : (∑ S ∈ F, (d : ℤ) ^ 2) ≤
      ∑ S ∈ F, (2 * (S.card : ℤ) - (n : ℤ)) ^ 2 :=
    Finset.sum_le_sum hterm
  have hle_all : (∑ S ∈ F, (2 * (S.card : ℤ) - (n : ℤ)) ^ 2) ≤
      ∑ S : Finset (Fin n), (2 * (S.card : ℤ) - (n : ℤ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hFsub
      (fun S _ _ => sq_nonneg (2 * (S.card : ℤ) - (n : ℤ)))
  have hvar := variance_identity n
  have hfinalZ : (d : ℤ) ^ 2 * (F.card : ℤ) ≤ (n : ℤ) * 2 ^ n := by
    calc
      (d : ℤ) ^ 2 * (F.card : ℤ) = ∑ S ∈ F, (d : ℤ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ S ∈ F, (2 * (S.card : ℤ) - (n : ℤ)) ^ 2 := hsumF
      _ ≤ ∑ S : Finset (Fin n), (2 * (S.card : ℤ) - (n : ℤ)) ^ 2 := hle_all
      _ = (n : ℤ) * 2 ^ n := hvar
  exact_mod_cast hfinalZ

/-- Bundled statement `ECDLP.R985.H3`. -/
theorem H3 :
    (∀ k : ℕ,
        2 ^ (2 * k) ≤ (2 * k + 1) * Nat.choose (2 * k) k) ∧
      (∀ n : ℕ,
        (∑ S : Finset (Fin n),
          (2 * (S.card : ℤ) - (n : ℤ)) ^ 2) = (n : ℤ) * 2 ^ n) ∧
      (∀ n d : ℕ,
        d ^ 2 * (Finset.univ.filter (fun S : Finset (Fin n) =>
          d ≤ |2 * (S.card : ℤ) - (n : ℤ)|)).card ≤ n * 2 ^ n) :=
  ⟨central_binom_lower, variance_identity, chebyshev_tail_bound⟩

end VarianceAndTail

end LowWeightMITMBarrier
