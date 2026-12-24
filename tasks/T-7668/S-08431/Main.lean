import Mathlib

namespace ECDLP.R978

/-- Every nonnegative integer below `2^ell` has an exact `ell`-bit binary
representation as a sum of powers of two with Boolean coefficients. -/
private lemma binary_bits (ell T : ℕ) (hT : T < 2 ^ ell) :
    ∃ b : Fin ell → Bool,
      (∑ i : Fin ell, (if b i then (2 : ℕ) ^ (i : ℕ) else 0)) = T := by
  induction ell generalizing T with
  | zero =>
      have h0 : T = 0 := by omega
      subst h0
      exact ⟨fun i => i.elim0, by simp⟩
  | succ n ih =>
      have hpow : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
      have hT' : T < 2 * 2 ^ n := by simpa [hpow] using hT
      by_cases hlo : T < 2 ^ n
      · obtain ⟨b, hb⟩ := ih T hlo
        refine ⟨Fin.snoc b false, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, hb]
      · have hge : 2 ^ n ≤ T := Nat.le_of_not_gt hlo
        have hsub_lt : T - 2 ^ n < 2 ^ n := by omega
        obtain ⟨b, hb⟩ := ih (T - 2 ^ n) hsub_lt
        refine ⟨Fin.snoc b true, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, hb]
        omega

/-- ECDLP.R978.H2: exact `ell`-bit binary coverage for all residues below any
prime modulus `r ≤ 2^ell`.  This is the coverage direction of the concurrency
dichotomy: with `ell` concurrent blind-Schnorr sessions the attacker can
express every challenge `c < r` as a sum of `ell` chosen session challenges
`b_i * 2^i`. -/
theorem H2 (ell r T : ℕ) (hr : r ≤ 2 ^ ell) (hT : T < r) :
    ∃ b : Fin ell → Bool,
      (∑ i : Fin ell, (if b i then (2 : ℕ) ^ (i : ℕ) else 0)) = T := by
  exact binary_bits ell T (Nat.lt_of_lt_of_le hT hr)

end ECDLP.R978
