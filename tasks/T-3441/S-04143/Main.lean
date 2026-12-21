import Mathlib

theorem chaumPedersenSpecialSoundness
    {G : Type*} [AddCommGroup G]
    (P H Y Z A B : G) (c₁ c₂ s₁ s₂ : ℤ)
    (hP₁ : s₁ • P = A + c₁ • Y)
    (hP₂ : s₂ • P = A + c₂ • Y)
    (hH₁ : s₁ • H = B + c₁ • Z)
    (hH₂ : s₂ • H = B + c₂ • Z) :
    (s₁ - s₂) • P = (c₁ - c₂) • Y ∧
    (s₁ - s₂) • H = (c₁ - c₂) • Z := by
  constructor
  · rw [sub_smul, sub_smul, hP₁, hP₂]
    abel
  · rw [sub_smul, sub_smul, hH₁, hH₂]
    abel
