import Mathlib.Tactic

namespace ECDLP.R332Solver

/-- Formal-group law retaining the first nonlinear term. -/
def formalGroupLaw {R : Type*} [CommRing R] (c t s : R) : R :=
  t + s + c * t * s

/-- Linearization of the formal group on the kernel of reduction modulo
`p^2`. -/
theorem formal_group_linear_mod_p2 (p c : ℕ) (u v : ZMod (p * p)) :
    formalGroupLaw (c : ZMod (p * p))
        ((p : ZMod (p * p)) * u) ((p : ZMod (p * p)) * v) =
      (p : ZMod (p * p)) * u + (p : ZMod (p * p)) * v := by
  unfold formalGroupLaw
  have hp2 : (p : ZMod (p * p)) * (p : ZMod (p * p)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have hcross :
      (c : ZMod (p * p)) * ((p : ZMod (p * p)) * u) *
        ((p : ZMod (p * p)) * v) = 0 := by
    calc
      (c : ZMod (p * p)) * ((p : ZMod (p * p)) * u) *
          ((p : ZMod (p * p)) * v)
          = (c : ZMod (p * p)) * ((p : ZMod (p * p)) * (p : ZMod (p * p))) *
              (u * v) := by ring
      _ = 0 := by rw [hp2, mul_zero, zero_mul]
  rw [hcross, add_zero]

/-- Abstract Smart extraction map `w ↦ k*uP + r*w`. -/
def smartExtractMap (p : ℕ) (k r uP w : ZMod p) : ZMod p :=
  k * uP + r * w

theorem smart_anomalous_extract (p : ℕ) [Fact (Nat.Prime p)]
    (k uP wP wQ : ZMod p) (hu : uP ≠ 0) :
    smartExtractMap p k (p : ZMod p) uP wQ /
      smartExtractMap p 1 (p : ZMod p) uP wP = k := by
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  unfold smartExtractMap
  simp only [hp0, zero_mul, add_zero, one_mul]
  exact mul_div_cancel_right₀ k hu

/-- Lift invariance of the anomalous `k` extraction for arbitrary lift
parameters `wP, wQ`. -/
theorem smart_anomalous_lift_invariance (p : ℕ) [Fact (Nat.Prime p)]
    (k uP wP wQ : ZMod p) (hu : uP ≠ 0) :
    smartExtractMap p k (p : ZMod p) uP wQ /
      smartExtractMap p 1 (p : ZMod p) uP wP = k :=
  smart_anomalous_extract p k uP wP wQ hu

/-- Kernel-checked bit-length bounds for the inline 64/96/128-bit anomalous
curves. -/
theorem anomalous_curve_bit_bounds :
    (2 ^ 63 < 12682136633353437319 ∧
      12682136633353437319 < 2 ^ 64) ∧
    (2 ^ 95 < 54469361728608593860020416569 ∧
      54469361728608593860020416569 < 2 ^ 96) ∧
    (2 ^ 127 < 233944127258145204639164568595515701719 ∧
      233944127258145204639164568595515701719 < 2 ^ 128) := by
  norm_num

/-- Packaged Smart-solver support facts. -/
theorem main (p : ℕ) [Fact (Nat.Prime p)] (k uP wP wQ : ZMod p)
    (hu : uP ≠ 0) :
    (smartExtractMap p k (p : ZMod p) uP wQ /
        smartExtractMap p 1 (p : ZMod p) uP wP = k) ∧
    (2 ^ 63 < 12682136633353437319 ∧
      12682136633353437319 < 2 ^ 64) := by
  exact ⟨smart_anomalous_extract p k uP wP wQ hu,
    anomalous_curve_bit_bounds.1⟩

end ECDLP.R332Solver
