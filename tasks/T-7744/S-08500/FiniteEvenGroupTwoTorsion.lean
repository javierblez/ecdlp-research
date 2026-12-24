import Mathlib

open scoped Classical

namespace FiniteEvenGroupTwoTorsion

/-- Every finite additive commutative group of even cardinality contains a
nonzero element killed by `2`. -/
theorem exists_nonzero_two_torsion_of_even_card {H : Type*} [AddCommGroup H]
    [Fintype H] (heven : Even (Fintype.card H)) :
    ∃ x : H, x ≠ 0 ∧ (2 : ℕ) • x = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hcard : Fintype.card (Multiplicative H) = Fintype.card H :=
    Fintype.card_congr (Multiplicative.ofAdd (α := H))
  have hdvd : 2 ∣ Fintype.card (Multiplicative H) := by
    rw [hcard]
    exact even_iff_two_dvd.mp heven
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := Multiplicative H) 2 hdvd
  refine ⟨Multiplicative.toAdd x, ?_, ?_⟩
  · intro hzero
    have hx0 : x = 1 := by
      have h' := congrArg Multiplicative.ofAdd hzero
      simpa using h'
    rw [hx0] at hx
    norm_num at hx
  · have hpow : x ^ 2 = 1 := by
      have := pow_orderOf_eq_one x
      rwa [hx] at this
    have h' := congrArg Multiplicative.toAdd hpow
    simpa [pow_two, two_nsmul] using h'

end FiniteEvenGroupTwoTorsion
