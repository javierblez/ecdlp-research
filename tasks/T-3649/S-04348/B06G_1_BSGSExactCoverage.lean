import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B06G_1

/-- Exact `m × m` BSGS search-space coverage: for any `0 < m` and `x < m * m`,
    there exist giant-step index `q < m` and baby-step index `r < m` with `x = q * m + r`. -/
theorem bsgs_decomp_exists (m x : ℕ) (hm : 0 < m) (hx : x < m * m) :
    ∃ q r : ℕ, q < m ∧ r < m ∧ x = q * m + r := by
  refine ⟨x / m, x % m, ?_, Nat.mod_lt x hm, ?_⟩
  · exact Nat.div_lt_of_lt_mul hx
  · have h := Nat.div_add_mod x m
    rw [Nat.mul_comm] at h
    exact h.symm

/-- Bidirectional BSGS group-level match equivalence over any `AddCommGroup G`:
    `Q = (q * m + r) • P` if and only if giant step `Q - (q * m) • P` collides with baby step `r • P`. -/
theorem bsgs_match_iff {G : Type*} [AddCommGroup G] (P Q : G) (q m r : ℤ) :
    Q = (q * m + r) • P ↔ Q - (q * m) • P = r • P := by
  rw [add_zsmul]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    have hadd := congrArg (· + (q * m) • P) h
    have hl : Q - (q * m) • P + (q * m) • P = Q := by abel
    have hr : r • P + (q * m) • P = (q * m) • P + r • P := by abel
    rw [hl, hr] at hadd
    exact hadd

end B06G_1
