import Mathlib.Tactic.Linarith

/-!
# R146.2: Floyd Cycle-Finding Meeting-Index Existence
For any tail length `mu` and positive cycle length `lam > 0`, choosing
`k = (mu / lam + 1) * lam` satisfies `mu <= k` and `lam | k`.
-/

theorem floyd_cycle_meeting_index (mu lam : ℕ) (hlam : 0 < lam) :
    ∃ k, mu ≤ k ∧ lam ∣ k := by
  refine ⟨(mu / lam + 1) * lam, ?_, ⟨mu / lam + 1, by rw [mul_comm]⟩⟩
  have hdiv := Nat.div_add_mod mu lam
  have hmod := Nat.mod_lt mu hlam
  have hcomm : lam * (mu / lam) = (mu / lam) * lam := mul_comm lam (mu / lam)
  nlinarith
