import Mathlib.Tactic

namespace ECDLP.R353J0

/-- The 12th cyclotomic polynomial `Phi_12(x) = x^4 - x^2 + 1`. -/
def phi12 (x : ℤ) : ℤ :=
  x ^ 4 - x ^ 2 + 1

/-- Explicit identity `Phi_12(x) * (x^8 + x^6 - x^2 - 1) = x^12 - 1`. -/
theorem phi12_dvd_pow12_sub_one (x : ℤ) :
    phi12 x ∣ x ^ 12 - 1 := by
  refine ⟨x ^ 8 + x ^ 6 - x ^ 2 - 1, ?_⟩
  unfold phi12
  ring

/-- `ECDLP.R353J0.H3`: if `r` divides `Phi_12(p) = p^4 - p^2 + 1`,
then `r` divides `p^12 - 1`. -/
theorem H3 (p r : ℤ) (h : r ∣ phi12 p) :
    r ∣ p ^ 12 - 1 := by
  exact dvd_trans h (phi12_dvd_pow12_sub_one p)

/-- Packaged synthesis theorem: `H3` together with the explicit factorization
witness for `p^12 - 1`. -/
theorem main (p r : ℤ) (h : r ∣ phi12 p) :
    r ∣ p ^ 12 - 1 ∧
      ∃ q : ℤ, p ^ 12 - 1 = q * phi12 p := by
  constructor
  · exact H3 p r h
  · rcases phi12_dvd_pow12_sub_one p with ⟨q, hq⟩
    exact ⟨q, by rw [hq]; ring⟩

end ECDLP.R353J0
