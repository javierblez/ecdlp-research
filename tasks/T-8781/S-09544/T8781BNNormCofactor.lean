import Mathlib.Tactic

/-!
# T-8781 (`ECDLP.R412J0.H3`): BN CM norm, G2 cofactor, and r(u) = 1 mod 6

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R412J0`.
-/

namespace ECDLP.R412J0

/-- BN curve characteristic parameter `p(u)` over `Int`. -/
def bnPZ (u : ℤ) : ℤ :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- BN subgroup order parameter `r(u)` over `Int`. -/
def bnRZ (u : ℤ) : ℤ :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- BN Frobenius trace parameter `t(u) = 6 u^2 + 1` over `Int`. -/
def bnTZ (u : ℤ) : ℤ := 6 * u ^ 2 + 1

/-- **T-8781 target theorem `ECDLP.R412J0.H3`** over `ℤ`:
`4 p - t^2 = 3 (6u^2+4u+1)^2`, `p+1-t=r`, `2p-r = r+12u^2`, and
`r(u) = 1 mod 6`. -/
theorem H3 (u : ℤ) :
    4 * bnPZ u - (bnTZ u) ^ 2 =
        3 * (6 * u ^ 2 + 4 * u + 1) ^ 2 ∧
      bnPZ u + 1 - bnTZ u = bnRZ u ∧
      2 * bnPZ u - bnRZ u = bnRZ u + 12 * u ^ 2 ∧
      (6 : ℤ) ∣ bnRZ u - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bnPZ bnTZ
    ring
  · unfold bnPZ bnTZ bnRZ
    ring
  · unfold bnPZ bnRZ
    ring
  · unfold bnRZ
    exact ⟨6 * u ^ 4 + 6 * u ^ 3 + 3 * u ^ 2 + u, by ring⟩

end ECDLP.R412J0
