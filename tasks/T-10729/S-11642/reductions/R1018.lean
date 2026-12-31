import Mathlib.Tactic

namespace ECDLP.R1018

-- ECDLP.R1018.H1 — G₆-automorphism cyclotomic eigenvalue and collision-recovery algebra.
--
-- For prime-order j = 0 CM curves E_b / F_p : y² = x³ + b over pseudo-Mersenne primes
-- p = 2ᵏ - c ≡ 1 (mod 3), a = 0, b ∈ F_p^*, prime order r > 3, cofactor h = 1, order-3
-- endomorphism φ(x, y) = (βx, y) with φ(P) = [λ]P and λ² + λ + 1 ≡ 0 (mod r).
--
-- Writing λ² + λ + 1 = q·r as an integer identity (λ a representative mod r, q ∈ ℤ), this file
-- proves the exact integer ring identities:
--
--   (H1a) λ³ - 1 = (λ - 1) · q · r          (so λ³ ≡ 1 (mod r))
--   (H1b) Φ₆(-λ) = (-λ)² - (-λ) + 1 = q·r    (so Φ₆(-λ) ≡ 0 (mod r))
--   (H1c) (-λ)⁶ - 1 = (λ - 1)(λ³ + 1) · q·r   (so (-λ)⁶ ≡ 1 (mod r))
--   (H1d) (a₁ + b₁·n) - s·e·(a₂ + b₂·n) = k·r  ⟹  (b₁ - s·e·b₂)·n - (s·e·a₂ - a₁) = k·r
--
-- The fruitless self-collision condition b₁ ≡ s·e·b₂ (mod r) makes the n-coefficient of the
-- recovery identity vanish mod r, so no information about n leaks (documented in the report).

/-- (H1a) Cyclotomic eigenvalue: λ² + λ + 1 = q·r implies λ³ - 1 = (λ - 1)·q·r,
  i.e. λ³ ≡ 1 (mod r). -/
theorem lam_cubed_minus_one (lam q r : ℤ) (h : lam ^ 2 + lam + 1 = q * r) :
    lam ^ 3 - 1 = (lam - 1) * q * r := by
  have h₁ : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
  rw [h₁]
  rw [h]
  <;> ring

/-- (H1b) Sixth cyclotomic polynomial: Φ₆(-λ) = (-λ)² - (-λ) + 1 = λ² + λ + 1 = q·r,
  so Φ₆(-λ) ≡ 0 (mod r). -/
theorem phi6_neglam_eq_qr (lam q r : ℤ) (h : lam ^ 2 + lam + 1 = q * r) :
    (-lam) ^ 2 - (-lam) + 1 = q * r := by
  have h₁ : (-lam) ^ 2 - (-lam) + 1 = lam ^ 2 + lam + 1 := by ring
  rw [h₁]
  exact h

/-- (H1c) (-λ)⁶ - 1 = λ⁶ - 1 = (λ³ - 1)(λ³ + 1) = (λ - 1)(λ² + λ + 1)(λ³ + 1)
  = (λ - 1)(λ³ + 1)·q·r. -/
theorem neglam_sixth_minus_one (lam q r : ℤ) (h : lam ^ 2 + lam + 1 = q * r) :
    (-lam) ^ 6 - 1 = (lam - 1) * (lam ^ 3 + 1) * q * r := by
  have h₁ : (-lam) ^ 6 - 1 = lam ^ 6 - 1 := by ring
  have h₂ : lam ^ 6 - 1 = (lam ^ 3 - 1) * (lam ^ 3 + 1) := by ring
  have h₃ : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
  calc
    (-lam) ^ 6 - 1 = lam ^ 6 - 1 := by rw [h₁]
    _ = (lam ^ 3 - 1) * (lam ^ 3 + 1) := by rw [h₂]
    _ = (lam - 1) * (lam ^ 2 + lam + 1) * (lam ^ 3 + 1) := by rw [h₃]
    _ = (lam - 1) * (q * r) * (lam ^ 3 + 1) := by rw [h]
    _ = (lam - 1) * (lam ^ 3 + 1) * q * r := by ring

/-- (H1d) G₆-orbit collision recovery: from
  (a₁ + b₁·n) - s·e·(a₂ + b₂·n) = k·r,
  recover
  (b₁ - s·e·b₂)·n - (s·e·a₂ - a₁) = k·r.
  Pure rearrangement of the same comm-ring identity. -/
theorem collision_recovery {R : Type*} [CommRing R]
    (a₁ b₁ n s e a₂ b₂ k r : R)
    (h : (a₁ + b₁ * n) - s * e * (a₂ + b₂ * n) = k * r) :
    (b₁ - s * e * b₂) * n - (s * e * a₂ - a₁) = k * r := by
  calc
    (b₁ - s * e * b₂) * n - (s * e * a₂ - a₁)
        = (b₁ - s * e * b₂) * n + (a₁ - s * e * a₂) := by
          ring
    _ = (a₁ + b₁ * n) - s * e * (a₂ + b₂ * n) := by ring
    _ = k * r := by rw [h]

/-- ECDLP.R1018.H1: the four algebraic identities together. -/
theorem H1 (r : ℤ) (a₁ b₁ n s e a₂ b₂ k lam q : ℤ)
    (hlam : lam ^ 2 + lam + 1 = q * r)
    (hcoll : (a₁ + b₁ * n) - s * e * (a₂ + b₂ * n) = k * r) :
    (lam ^ 3 - 1 = (lam - 1) * q * r) ∧
    ((-lam) ^ 2 - (-lam) + 1 = q * r) ∧
    ((-lam) ^ 6 - 1 = (lam - 1) * (lam ^ 3 + 1) * q * r) ∧
    ((b₁ - s * e * b₂) * n - (s * e * a₂ - a₁) = k * r) := by
  exact ⟨
    lam_cubed_minus_one lam q r hlam,
    phi6_neglam_eq_qr lam q r hlam,
    neglam_sixth_minus_one lam q r hlam,
    by
      calc
        (b₁ - s * e * b₂) * n - (s * e * a₂ - a₁)
            = (b₁ - s * e * b₂) * n + (a₁ - s * e * a₂) := by ring
        _ = (a₁ + b₁ * n) - s * e * (a₂ + b₂ * n) := by ring
        _ = k * r := by rw [hcoll]
  ⟩

end ECDLP.R1018
