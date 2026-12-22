import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

namespace B53G_1

open Finset

def ultraGate {F : Type*} [Field F] (qL qR qO qM qC q4 qE a b c d : F) : F :=
  qL * a + qR * b + qO * c + qM * a * b + qC + q4 * d + qE * a ^ 5

/-- `UltraPlonk` / `TurboPlonk` Custom Arithmetic & Poseidon S-Box Gate +
    Random-Linear Power Batch Completeness & 3-Challenge Vandermonde Extraction over ANY `Field F`. -/
theorem ultraplonk_custom_gate_and_vandermonde_batch {F : Type*} [Field F] :
    (∀ a b c d : F, ultraGate 0 0 (-1) 0 0 0 1 a b c d = 0 ↔ c = a ^ 5) ∧
    (∀ a b c d : F, ultraGate 1 1 (-1) 0 0 1 0 a b c d = 0 ↔ c = a + b + d) ∧
    (∀ (m : ℕ) (C : Fin m → F), (∀ k : Fin m, C k = 0) → ∀ γ : F, ∑ k : Fin m, γ ^ k.val * C k = 0) ∧
    (∀ (C0 C1 C2 γ1 γ2 γ3 : F), γ1 ≠ γ2 → γ1 ≠ γ3 → γ2 ≠ γ3 →
      C0 + γ1 * C1 + γ1 ^ 2 * C2 = 0 →
      C0 + γ2 * C1 + γ2 ^ 2 * C2 = 0 →
      C0 + γ3 * C1 + γ3 ^ 2 * C2 = 0 →
      C0 = 0 ∧ C1 = 0 ∧ C2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d; unfold ultraGate
    constructor
    · intro h
      calc c = a ^ 5 - (0 * a + 0 * b + (-1) * c + 0 * a * b + 0 + 0 * d + 1 * a ^ 5) := by ring
        _ = a ^ 5 - 0 := by rw [h]
        _ = a ^ 5 := by ring
    · intro h; rw [h]; ring
  · intro a b c d; unfold ultraGate
    constructor
    · intro h
      calc c = a + b + d - (1 * a + 1 * b + (-1) * c + 0 * a * b + 0 + 1 * d + 0 * a ^ 5) := by ring
        _ = a + b + d - 0 := by rw [h]
        _ = a + b + d := by ring
    · intro h; rw [h]; ring
  · intro m C hC γ
    apply sum_eq_zero
    intro k _; rw [hC k, mul_zero]
  · intro C0 C1 C2 γ1 γ2 γ3 h12 h13 h23 e1 e2 e3
    have d12 : γ1 - γ2 ≠ 0 := sub_ne_zero.mpr h12
    have d13 : γ1 - γ3 ≠ 0 := sub_ne_zero.mpr h13
    have d23 : γ2 - γ3 ≠ 0 := sub_ne_zero.mpr h23
    have h12eq : (γ1 - γ2) * (C1 + (γ1 + γ2) * C2) = 0 := by
      calc (γ1 - γ2) * (C1 + (γ1 + γ2) * C2)
          = (C0 + γ1 * C1 + γ1 ^ 2 * C2) - (C0 + γ2 * C1 + γ2 ^ 2 * C2) := by ring
        _ = 0 - 0 := by rw [e1, e2]
        _ = 0 := by ring
    have h13eq : (γ1 - γ3) * (C1 + (γ1 + γ3) * C2) = 0 := by
      calc (γ1 - γ3) * (C1 + (γ1 + γ3) * C2)
          = (C0 + γ1 * C1 + γ1 ^ 2 * C2) - (C0 + γ3 * C1 + γ3 ^ 2 * C2) := by ring
        _ = 0 - 0 := by rw [e1, e3]
        _ = 0 := by ring
    have l12 : C1 + (γ1 + γ2) * C2 = 0 := (mul_eq_zero.mp h12eq).resolve_left d12
    have l13 : C1 + (γ1 + γ3) * C2 = 0 := (mul_eq_zero.mp h13eq).resolve_left d13
    have h23eq : (γ2 - γ3) * C2 = 0 := by
      calc (γ2 - γ3) * C2 = (C1 + (γ1 + γ2) * C2) - (C1 + (γ1 + γ3) * C2) := by ring
        _ = 0 - 0 := by rw [l12, l13]
        _ = 0 := by ring
    have hC2 : C2 = 0 := (mul_eq_zero.mp h23eq).resolve_left d23
    have hC1 : C1 = 0 := by
      calc C1 = (C1 + (γ1 + γ2) * C2) - (γ1 + γ2) * C2 := by ring
        _ = 0 - (γ1 + γ2) * 0 := by rw [l12, hC2]
        _ = 0 := by ring
    have hC0 : C0 = 0 := by
      calc C0 = (C0 + γ1 * C1 + γ1 ^ 2 * C2) - γ1 * C1 - γ1 ^ 2 * C2 := by ring
        _ = 0 - γ1 * 0 - γ1 ^ 2 * 0 := by rw [e1, hC1, hC2]
        _ = 0 := by ring
    exact ⟨hC0, hC1, hC2⟩

end B53G_1
