import Mathlib.Tactic

theorem crandall_two_limb_product_folding {p M c a₀ a₁ b₀ b₁ : ℤ} (hp : p = M - c) :
    p ∣ ((a₁ * M + a₀) * (b₁ * M + b₀) - (a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀)) := by
  have h₁ : (a₁ * M + a₀) * (b₁ * M + b₀) - (a₁ * b₁ * c ^ 2 + (a₁ * b₀ + a₀ * b₁) * c + a₀ * b₀) = p * (a₁ * b₁ * (M + c) + (a₁ * b₀ + a₀ * b₁)) := by
    have h₂ : M = c + p := by linarith
    rw [h₂]
    ring_nf
    <;>
    (try simp [mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]) <;>
    (try ring_nf at *) <;>
    (try nlinarith)
  
  rw [h₁]
  -- p ∣ p · x by taking x as the witness
  use (a₁ * b₁ * (M + c) + (a₁ * b₀ + a₀ * b₁))
  <;> ring_nf
