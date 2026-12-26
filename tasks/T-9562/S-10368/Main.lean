import Mathlib

/-- Eisenstein ω-rotation closure of the GLV kernel lattice.

For any `r lam x y : ℤ` with `r ∣ lam² + lam + 1` and `r ∣ x + lam·y`, prove:
1. `r ∣ -y + lam·(x − y)` — the ω-rotated vector `(-y, x − y)` remains in the GLV kernel lattice `L_lam`;
2. `eisNorm (-y) (x − y) = eisNorm x y`, where `eisNorm a b = a² − a·b + b²`.

Both parts follow by pure ring algebra over ℤ:

  -y + lam·(x − y) = lam·(x + lam·y) − y·(lam² + lam + 1)

  (-y)² − (−y)(x − y) + (x − y)² = x² − x·y + y²

-/

theorem h2 {r lam x y : ℤ} (hr₁ : r ∣ lam ^ 2 + lam + 1) (hr₂ : r ∣ x + lam * y) :
    r ∣ -y + lam * (x - y) ∧ ((-y) ^ 2 - (-y) * (x - y) + (x - y) ^ 2 = x ^ 2 - x * y + y ^ 2) := by
  have h₁ : r ∣ -y + lam * (x - y) := by
    have h₂ : -y + lam * (x - y) = lam * (x + lam * y) - y * (lam ^ 2 + lam + 1) := by ring
    rw [h₂]
    -- r ∣ lam·(x + lam·y) because r ∣ (x + lam·y)
    have h₃ : r ∣ lam * (x + lam * y) := dvd_mul_of_dvd_right hr₂ lam
    -- r ∣ y·(lam² + lam + 1) because r ∣ (lam² + lam + 1)
    have h₄ : r ∣ y * (lam ^ 2 + lam + 1) := dvd_mul_of_dvd_right hr₁ y
    -- r divides the difference of the two multiples
    exact dvd_sub h₃ h₄
  
  have h₂ : ((-y) ^ 2 - (-y) * (x - y) + (x - y) ^ 2 : ℤ) = x ^ 2 - x * y + y ^ 2 := by
    ring
  
  exact ⟨h₁, h₂⟩
