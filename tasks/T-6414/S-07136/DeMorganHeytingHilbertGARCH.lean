import Mathlib.Tactic

/-!
# De Morgan Laws, Heyting Residuation, Hilbert Hotel, and GARCH(1,1)

Five lattice/logic, cardinality, and econometrics theorems:
1. Boolean algebra De Morgan laws.
2. Heyting algebra residuation adjunction.
3. Hilbert Hotel shift injectivity and room-0 omission.
4. GARCH(1,1) unconditional variance finite positivity.
5. Cosine annealing learning-rate schedule bounds [eta_min, eta_max].
-/

namespace DeMorganHeytingHilbertGARCH

theorem bool_de_morgan {α : Type*} [BooleanAlgebra α] (a b : α) :
    (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ ∧ (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ :=
  ⟨compl_sup, compl_inf⟩

theorem heyting_adjoint {α : Type*} [HeytingAlgebra α] (a b c : α) :
    a ⊓ b ≤ c ↔ a ≤ b ⇨ c :=
  le_himp_iff.symm

theorem hilbert_shift :
    Function.Injective (fun n : ℕ => n + 1) ∧ ∀ n : ℕ, n + 1 ≠ 0 :=
  ⟨Nat.succ_injective, Nat.succ_ne_zero⟩

theorem garch11_var {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (om a b : K) (hom : 0 < om) (hab0 : 0 ≤ a + b) (hab1 : a + b < 1) :
    om ≤ om / (1 - a - b) ∧ (om / (1 - a - b)) * (1 - a - b) = om := by
  have hd : 0 < 1 - a - b := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith), div_mul_cancel₀ om hd.ne'⟩

theorem cosine_annealing_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (emin emax c : K) (hle : emin ≤ emax) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    let lr := emin + (emax - emin) * (1 + c) / 2
    emin ≤ lr ∧ lr ≤ emax := by
  dsimp only
  have h1 : 0 ≤ (1 + c) / 2 := by linarith
  have h2 : (1 + c) / 2 ≤ 1 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

end DeMorganHeytingHilbertGARCH
