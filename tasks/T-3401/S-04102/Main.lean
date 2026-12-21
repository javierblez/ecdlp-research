import Mathlib

theorem interval_shift {G : Type*} [AddCommGroup G] (P Q : G) (k a b : ℤ)
    (hQ : Q = k • P) (hk : a ≤ k ∧ k ≤ b) :
    (0 ≤ k - a ∧ k - a ≤ b - a) ∧ Q - a • P = (k - a) • P := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [hQ, sub_smul]
