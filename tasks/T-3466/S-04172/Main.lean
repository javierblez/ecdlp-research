import Mathlib

theorem pohlig_residual_shift
    {G : Type*} [AddCommGroup G]
    (G0 Q : G) (x xj : ℤ) (p j : ℕ)
    (hQ : Q = x • G0)
    (hdiv : ((p : ℤ) ^ j) ∣ (x - xj)) :
    Q - xj • G0 = (x - xj) • G0 ∧
      ∃ Y : G, (x - xj) • G0 = ((p : ℤ) ^ j) • Y := by
  constructor
  · subst hQ
    rw [sub_zsmul, sub_eq_add_neg]
  · rcases hdiv with ⟨k, hk⟩
    refine ⟨k • G0, ?_⟩
    rw [hk, mul_zsmul]
