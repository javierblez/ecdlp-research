import Mathlib

namespace EcdlpJ0Ext

/-- #E(F_p) for a curve of Frobenius trace t. -/
def cardFp (p t : ℤ) : ℤ := p + 1 - t

/-- #E(F_{p^2}) using trace t_2 = t^2 - 2p. -/
def cardFp2 (p t : ℤ) : ℤ := p^2 + 1 - (t^2 - 2 * p)

/-- Frobenius trace t_3 = t^3 - 3pt over F_{p^3}. -/
def trace3 (p t : ℤ) : ℤ := t^3 - 3 * p * t

/-- #E(F_{p^3}). -/
def cardFp3 (p t : ℤ) : ℤ := p^3 + 1 - trace3 p t

/-- #E'(F_{p^3}) for the quadratic twist (trace -t_3). -/
def cardFp3Twist (p t : ℤ) : ℤ := p^3 + 1 + trace3 p t

/-- #E(F_{p^6}) using t_6 = t_3^2 - 2p^3. -/
def cardFp6 (p t : ℤ) : ℤ := p^6 + 1 - (trace3 p t ^ 2 - 2 * p^3)

/-- Supersingular t = 0: #E(F_p) = p + 1 divides p^2 - 1. -/
theorem supersingular_order_dvd (p : ℤ) : (p + 1) ∣ (p^2 - 1) :=
  ⟨p - 1, by ring⟩

theorem supersingular_card_fp (p : ℤ) : cardFp p 0 = p + 1 := by
  unfold cardFp
  ring

/-- Supersingular t = 0: #E(F_{p^2}) = (p + 1)^2. -/
theorem supersingular_card_fp2 (p : ℤ) : cardFp2 p 0 = (p + 1)^2 := by
  unfold cardFp2
  ring

/-- Exact F_{p^6} curve/twist order factorization at F_{p^3}. -/
theorem fp6_order_factorization (p t : ℤ) :
    cardFp6 p t = cardFp3 p t * cardFp3Twist p t := by
  unfold cardFp6 cardFp3 cardFp3Twist trace3
  ring

/-- Cornacchia D = 3 CM equation 4p - t^2 = 3y^2 is preserved under
quadratic base extension to F_{p^2}, with t_2 = t^2 - 2p. -/
theorem cm_d3_quadratic_extension (p t y : ℤ) (h : 4 * p - t^2 = 3 * y^2) :
    4 * p^2 - (t^2 - 2 * p)^2 = 3 * (t * y)^2 := by
  have hfac : 4 * p^2 - (t^2 - 2 * p)^2 = t^2 * (4 * p - t^2) := by ring
  rw [hfac, h]
  ring

end EcdlpJ0Ext
