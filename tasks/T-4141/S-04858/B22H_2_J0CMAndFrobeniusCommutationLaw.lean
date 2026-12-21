import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B22H_2

def cmPhi {F : Type*} [Field F] (β : F) (P : F × F) : F × F := (β * P.1, P.2)
def frobPi {F : Type*} [Field F] (σ : F →+* F) (P : F × F) : F × F := (σ P.1, σ P.2)

/-- `j = 0` CM Endomorphism vs Frobenius Commutation Dichotomy over ANY `Field F`:
    for `E_b : y^2 = x^3 + b` (`σ(b) = b`) with primitive cube root `β^2 + β + 1 = 0`:
    1. Both `φ(x, y) = (β*x, y)` and `π(x, y) = (σ(x), σ(y))` preserve `E_b`.
    2. **Ordinary case (`σ(β) = β`, `p ≡ 1 mod 3`)**: `π(φ(P)) = φ(π(P))` (commutative `End(E) = ℤ[ω]`).
    3. **Supersingular case (`σ(β) = β^2`, `p ≡ 2 mod 3`)**:
       `π(φ(P)) = φ(φ(π(P)))`, `π(φ(φ(P))) = φ(π(P))`, AND `π(π(φ(P))) = φ(π(π(P)))`
       (non-commutative quaternion relation `π ∘ φ = φ^2 ∘ π`, while `π^2` lies in the center!). -/
theorem j0_cm_frobenius_commutation_dichotomy {F : Type*} [Field F]
    (σ : F →+* F) (b β : F) (P : F × F)
    (hβ : β ^ 2 + β + 1 = 0) (hb : σ b = b) (hpt : P.2 ^ 2 = P.1 ^ 3 + b) :
    ((cmPhi β P).2 ^ 2 = (cmPhi β P).1 ^ 3 + b) ∧
    ((frobPi σ P).2 ^ 2 = (frobPi σ P).1 ^ 3 + b) ∧
    (σ β = β → frobPi σ (cmPhi β P) = cmPhi β (frobPi σ P)) ∧
    (σ β = β ^ 2 →
      frobPi σ (cmPhi β P) = cmPhi β (cmPhi β (frobPi σ P)) ∧
      frobPi σ (cmPhi β (cmPhi β P)) = cmPhi β (frobPi σ P) ∧
      frobPi σ (frobPi σ (cmPhi β P)) = cmPhi β (frobPi σ (frobPi σ P))) := by
  have hβ3 : β ^ 3 = 1 := by
    calc β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
      _ = (β - 1) * 0 + 1 := by rw [hβ]
      _ = 1 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cmPhi; dsimp only
    calc P.2 ^ 2 = P.1 ^ 3 + b := hpt
      _ = 1 * P.1 ^ 3 + b := by ring
      _ = β ^ 3 * P.1 ^ 3 + b := by rw [hβ3]
      _ = (β * P.1) ^ 3 + b := by ring
  · unfold frobPi; dsimp only
    calc σ P.2 ^ 2 = σ (P.2 ^ 2) := (map_pow σ P.2 2).symm
      _ = σ (P.1 ^ 3 + b) := by rw [hpt]
      _ = σ (P.1 ^ 3) + σ b := map_add σ _ _
      _ = σ P.1 ^ 3 + b := by rw [map_pow, hb]
  · intro hord
    unfold frobPi cmPhi; dsimp only
    apply Prod.ext
    · rw [map_mul, hord]
    · rfl
  · intro hss
    have hσβ2 : σ (β ^ 2) = β := by
      calc σ (β ^ 2) = (σ β) ^ 2 := map_pow σ β 2
        _ = (β ^ 2) ^ 2 := by rw [hss]
        _ = β ^ 3 * β := by ring
        _ = 1 * β := by rw [hβ3]
        _ = β := one_mul β
    refine ⟨?_, ?_, ?_⟩
    · unfold frobPi cmPhi; dsimp only
      apply Prod.ext
      · rw [map_mul, hss]; ring
      · rfl
    · unfold frobPi cmPhi; dsimp only
      apply Prod.ext
      · rw [map_mul, map_mul, hss]
        calc β ^ 2 * (β ^ 2 * σ P.1) = β ^ 3 * (β * σ P.1) := by ring
          _ = 1 * (β * σ P.1) := by rw [hβ3]
          _ = β * σ P.1 := one_mul _
      · rfl
    · unfold frobPi cmPhi; dsimp only
      apply Prod.ext
      · rw [map_mul, hss, map_mul, hσβ2]
      · rfl

end B22H_2
