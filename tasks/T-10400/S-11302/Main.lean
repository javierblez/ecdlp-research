import Mathlib

/- ECDLP.R1007.H2: exact F_{p^n} extension trace recurrence and base-order divisibility.
   All statements are for integers p,t (p will be prime in applications). -/
namespace ECDLP

def N1 (p t : ℤ) : ℤ := p + 1 - t
def N2 (p t : ℤ) : ℤ := p^2 + 1 - (t^2 - 2*p)
def N3 (p t : ℤ) : ℤ := p^3 + 1 - (t^3 - 3*p*t)
def C2 (p t : ℤ) : ℤ := p + 1 + t
def C3 (p t : ℤ) : ℤ := p^2 - p + 1 + (p + 1)*t + t^2

/-- Frobenius trace over F_{p^2}: t_2 = t^2 - 2p. -/
theorem trace_recurrence_n2 (p t : ℤ) :
    p^2 + 1 - (t^2 - 2*p) = (p + 1 - t)*(p + 1 + t) := by
  ring

/-- Frobenius trace over F_{p^3}: t_3 = t^3 - 3pt. -/
theorem trace_recurrence_n3 (p t : ℤ) :
    p^3 + 1 - (t^3 - 3*p*t) = (p + 1 - t)*(p^2 - p + 1 + (p + 1)*t + t^2) := by
  ring

/-- Base order divides the F_{p^2} order with cofactor C_2. -/
theorem divisibility_n2 (p t : ℤ) :
    N2 p t = N1 p t * C2 p t := by
  dsimp [N2, N1, C2]
  ring

/-- Base order divides the F_{p^3} order with cofactor C_3. -/
theorem divisibility_n3 (p t : ℤ) :
    N3 p t = N1 p t * C3 p t := by
  dsimp [N3, N1, C3]
  ring

/-- Under the Hasse bound t^2 ≤ 4p and p ≥ 16, the cofactor C_2 = p+1+t satisfies
    p/2 < C_2 < 2p (explicit constants, so C_2 = Theta(p)). -/
theorem cofactor_n2_growth (p t : ℤ) (hp : (16:ℤ) ≤ p) (hH : t^2 ≤ 4*p) :
    (p:ℝ)/2 < (C2 p t : ℝ) ∧ (C2 p t : ℝ) < 2*(p:ℝ) := by
  have hpR : (16:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have ht2 : (t:ℝ)^2 ≤ 4*(p:ℝ) := by exact_mod_cast hH
  have hnonneg : 0 ≤ (p:ℝ) := by linarith
  have h16 : 0 ≤ (p:ℝ) - 16 := by linarith
  have hprod : 0 ≤ (p:ℝ)*((p:ℝ) - 16) := mul_nonneg hnonneg h16
  have hsq : (t:ℝ)^2 ≤ ((p:ℝ)/2)^2 := by nlinarith [hprod]
  have habs : |(t:ℝ)| ≤ (p:ℝ)/2 := abs_le_of_sq_le_sq hsq (by positivity)
  rw [C2]
  push_cast
  constructor
  · have hle : -(p:ℝ)/2 ≤ (t:ℝ) := le_trans (by linarith) (neg_abs_le (t:ℝ))
    linarith
  · have hle2 : (t:ℝ) ≤ (p:ℝ)/2 := le_trans (le_abs_self (t:ℝ)) habs
    have hle3 : (p:ℝ) + 1 + (t:ℝ) ≤ (p:ℝ) + 1 + (p:ℝ)/2 := by linarith
    nlinarith

/-- Under the Hasse bound t^2 ≤ 4p and p ≥ 16, the cofactor C_3 satisfies
    p^2/4 < C_3 < 2p^2 (explicit constants, so C_3 = Theta(p^2)). -/
theorem cofactor_n3_growth (p t : ℤ) (hp : (16:ℤ) ≤ p) (hH : t^2 ≤ 4*p) :
    (p:ℝ)^2/4 < (C3 p t : ℝ) ∧ (C3 p t : ℝ) < 2*(p:ℝ)^2 := by
  have hpR : (16:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have ht2 : (t:ℝ)^2 ≤ 4*(p:ℝ) := by exact_mod_cast hH
  have hnonneg : 0 ≤ (p:ℝ) := by linarith
  have h16 : 0 ≤ (p:ℝ) - 16 := by linarith
  have hprod : 0 ≤ (p:ℝ)*((p:ℝ) - 16) := mul_nonneg hnonneg h16
  have hsq : (t:ℝ)^2 ≤ ((p:ℝ)/2)^2 := by nlinarith [hprod]
  have habs : |(t:ℝ)| ≤ (p:ℝ)/2 := abs_le_of_sq_le_sq hsq (by positivity)
  have hC3 : (C3 p t : ℝ) = (t:ℝ)^2 + ((p:ℝ)+1)*(t:ℝ) + (p:ℝ)^2 - (p:ℝ) + 1 := by
    simp [C3]
    ring
  constructor
  · rw [hC3]
    have hsquare : (t:ℝ)^2 + ((p:ℝ)+1)*(t:ℝ) + (p:ℝ)^2 - (p:ℝ) + 1 =
        ((t:ℝ) + ((p:ℝ)+1)/2)^2 + 3*((p:ℝ)-1)^2/4 := by
      ring
    rw [hsquare]
    have hnonneg_sq : 0 ≤ ((t:ℝ) + ((p:ℝ)+1)/2)^2 := sq_nonneg _
    have hlower : 3*((p:ℝ)-1)^2/4 ≤ (t:ℝ)^2 + ((p:ℝ)+1)*(t:ℝ) + (p:ℝ)^2 - (p:ℝ) + 1 := by
      linarith
    have hcmp : (p:ℝ)^2/4 < 3*((p:ℝ)-1)^2/4 := by
      have hquad : 0 < 2*(p:ℝ)^2 - 6*(p:ℝ) + 3 := by
        nlinarith [sq_nonneg ((p:ℝ) - 16), hprod]
      nlinarith
    linarith
  · rw [hC3]
    have h1 : (t:ℝ)^2 ≤ (p:ℝ)^2/4 := by nlinarith
    have h2 : ((p:ℝ)+1)*(t:ℝ) ≤ ((p:ℝ)+1)*((p:ℝ)/2) := by
      have hpt_nonneg : 0 ≤ (p:ℝ)+1 := by linarith
      calc ((p:ℝ)+1)*(t:ℝ) ≤ ((p:ℝ)+1)*|(t:ℝ)| :=
            mul_le_mul_of_nonneg_left (le_abs_self (t:ℝ)) hpt_nonneg
        _ ≤ ((p:ℝ)+1)*((p:ℝ)/2) :=
            mul_le_mul_of_nonneg_left habs hpt_nonneg
    have hsum : (t:ℝ)^2 + ((p:ℝ)+1)*(t:ℝ) + (p:ℝ)^2 - (p:ℝ) + 1 ≤
        (p:ℝ)^2/4 + ((p:ℝ)+1)*((p:ℝ)/2) + (p:ℝ)^2 - (p:ℝ) + 1 := by
      linarith
    have hfinal : (p:ℝ)^2/4 + ((p:ℝ)+1)*((p:ℝ)/2) + (p:ℝ)^2 - (p:ℝ) + 1 <
        2*(p:ℝ)^2 := by nlinarith
    linarith

end ECDLP
