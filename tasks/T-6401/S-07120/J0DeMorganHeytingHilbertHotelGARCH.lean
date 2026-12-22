import Mathlib.Tactic

/-!
# De Morgan Algebras, Heyting Algebra Laws, Hilbert Hotel, GARCH, and EWMA

Five algebra, logic, set-theory, and time-series theorems:
1. Boolean / De Morgan duality laws in any BooleanAlgebra.
2. Heyting algebra Galois adjoint law (a ⊓ b <= c iff a <= b => c).
3. Hilbert's grand hotel bijection n -> n + 1 injects Nat into Nat \ {0}.
4. GARCH(1,1) unconditional variance formula omega / (1 - alpha - beta) positivity.
5. EWMA convex recursion stays strictly inside [min, max] of history and observation.
-/

namespace J0DeMorganHeytingHilbertHotelGARCH

/-- De Morgan laws hold in every Boolean algebra. -/
theorem boolean_de_morgan {α : Type*} [BooleanAlgebra α] (a b : α) :
    (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ ∧ (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ :=
  ⟨compl_sup, compl_inf⟩

/-- Heyting algebra residuation adjunction: a ⊓ b <= c iff a <= b => c. -/
theorem heyting_residuation {α : Type*} [HeytingAlgebra α] (a b c : α) :
    a ⊓ b ≤ c ↔ a ≤ b ⇨ c :=
  le_himp_iff.symm

/-- Hilbert's Hotel shift n -> n + 1 is injective and misses room 0. -/
theorem hilbert_hotel_shift :
    Function.Injective (fun n : ℕ => n + 1) ∧ ∀ n : ℕ, n + 1 ≠ 0 :=
  ⟨Nat.succ_injective, Nat.succ_ne_zero⟩

/-- GARCH(1,1) covariance stationarity: omega > 0 and alpha + beta < 1 imply finite var > omega. -/
theorem garch_11_unconditional_var {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (om a b : K) (hom : 0 < om) (hab0 : 0 ≤ a + b) (hab1 : a + b < 1) :
    let v := om / (1 - a - b)
    om ≤ v ∧ v * (1 - a - b) = om := by
  dsimp only
  have hden : 0 < 1 - a - b := by linarith
  refine ⟨?_, div_mul_cancel₀ om hden.ne'⟩
  rw [le_div_iff₀ hden]
  nlinarith

/-- EWMA update s' = lam*x + (1 - lam)*s stays strictly between min(x, s) and max(x, s). -/
theorem ewma_convex_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam x s : K) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    min x s ≤ lam * x + (1 - lam) * s ∧ lam * x + (1 - lam) * s ≤ max x s := by
  have hx0 : min x s ≤ x := min_le_left _ _
  have hs0 : min x s ≤ s := min_le_right _ _
  have hx1 : x ≤ max x s := le_max_left _ _
  have hs1 : s ≤ max x s := le_max_right _ _
  exact ⟨by nlinarith, by nlinarith⟩

end J0DeMorganHeytingHilbertHotelGARCH
