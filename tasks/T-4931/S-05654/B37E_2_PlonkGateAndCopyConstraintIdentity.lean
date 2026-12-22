import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B37E_2

def plonkGate {F : Type*} [Field F] (qL qR qO qM qC a b c : F) : Prop :=
  qL * a + qR * b + qO * c + qM * (a * b) + qC = 0

/-- Plonk (GWC 2019) Universal Arithmetic Gate Specialization & 2-Cycle Copy-Constraint Wiring
    Soundness Theorem over ANY `Field F`. -/
theorem plonk_gate_and_copy_constraint_soundness {F : Type*} [Field F]
    (a b c v β γ k1 k2 : F) :
    (plonkGate 1 1 (-1) 0 0 a b c ↔ c = a + b) ∧
    (plonkGate 0 0 (-1) 1 0 a b c ↔ c = a * b) ∧
    (plonkGate (-1) 0 0 1 0 a a 0 ↔ a = 0 ∨ a = 1) ∧
    (plonkGate 1 0 0 0 (-v) a 0 0 ↔ a = v) ∧
    ((a + β * k1 + γ) * (b + β * k2 + γ) - (a + β * k2 + γ) * (b + β * k1 + γ) =
      (a - b) * β * (k2 - k1)) ∧
    (β ≠ 0 → k1 ≠ k2 →
      ((a + β * k1 + γ) * (b + β * k2 + γ) = (a + β * k2 + γ) * (b + β * k1 + γ) ↔ a = b)) := by
  have hwire : (a + β * k1 + γ) * (b + β * k2 + γ) - (a + β * k2 + γ) * (b + β * k1 + γ) =
      (a - b) * β * (k2 - k1) := by ring
  refine ⟨?_, ?_, ?_, ?_, hwire, ?_⟩
  · unfold plonkGate; constructor
    · intro h; calc c = a + b - (1 * a + 1 * b + -1 * c + 0 * (a * b) + 0) := by ring
        _ = a + b - 0 := by rw [h]
        _ = a + b := sub_zero _
    · intro h; rw [h]; ring
  · unfold plonkGate; constructor
    · intro h; calc c = a * b - (0 * a + 0 * b + -1 * c + 1 * (a * b) + 0) := by ring
        _ = a * b - 0 := by rw [h]
        _ = a * b := sub_zero _
    · intro h; rw [h]; ring
  · unfold plonkGate; constructor
    · intro h
      have hfac : a * (a - 1) = 0 := by
        calc a * (a - 1) = -1 * a + 0 * a + 0 * 0 + 1 * (a * a) + 0 := by ring
          _ = 0 := h
      rcases mul_eq_zero.mp hfac with ha0 | ha1
      · exact Or.inl ha0
      · exact Or.inr (sub_eq_zero.mp ha1)
    · rintro (rfl | rfl) <;> ring
  · unfold plonkGate; constructor
    · intro h; calc a = v + (1 * a + 0 * 0 + 0 * 0 + 0 * (a * 0) + -v) := by ring
        _ = v + 0 := by rw [h]
        _ = v := add_zero v
    · intro h; rw [h]; ring
  · intro hβ hk
    have hdk : k2 - k1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    constructor
    · intro heq
      have h0 : (a - b) * β * (k2 - k1) = 0 := by rw [← hwire, heq, sub_self]
      have h1 : (a - b) * β = 0 := (mul_eq_zero.mp h0).resolve_right hdk
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hβ)
    · intro hab; rw [hab]; ring

end B37E_2
