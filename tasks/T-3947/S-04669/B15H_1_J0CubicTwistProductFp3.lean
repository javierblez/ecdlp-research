import Mathlib.Tactic.Ring

namespace B15H_1

def eNorm (a : ℤ × ℤ) : ℤ := a.1 ^ 2 - a.1 * a.2 + a.2 ^ 2
def eMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

/-- Exact `j = 0` Frobenius cubing `π^3` norm & trace plus exact 3-cubic-twist factorizations
    of `#E(F_{p^3}) = N(π^3 - 1)` and its quadratic twist `#E'(F_{p^3}) = N(π^3 + 1)` over `ℤ`. -/
theorem j0_frobenius_cube_and_cubic_twist_products (c d : ℤ) :
    let pi := (c, d)
    let pi3 := eMul pi (eMul pi pi)
    let p := eNorm pi
    let t := 2 * c - d
    (eNorm pi3 = p ^ 3) ∧
    (2 * pi3.1 - pi3.2 = t ^ 3 - 3 * p * t) ∧
    (eNorm (c - 1, d) * eNorm (c, d - 1) * eNorm (c + 1, d + 1) = eNorm (pi3.1 - 1, pi3.2)) ∧
    (eNorm (c + 1, d) * eNorm (c, d + 1) * eNorm (c - 1, d - 1) = eNorm (pi3.1 + 1, pi3.2)) := by
  have hnm : ∀ a b : ℤ × ℤ, eNorm (eMul a b) = eNorm a * eNorm b := by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩; unfold eNorm eMul; ring
  have hfac1 : eMul (eMul (c - 1, d) (c, d - 1)) (c + 1, d + 1) =
      ((eMul (c, d) (eMul (c, d) (c, d))).1 - 1, (eMul (c, d) (eMul (c, d) (c, d))).2) := by
    unfold eMul; exact Prod.ext (by ring) (by ring)
  have hfac2 : eMul (eMul (c + 1, d) (c, d + 1)) (c - 1, d - 1) =
      ((eMul (c, d) (eMul (c, d) (c, d))).1 + 1, (eMul (c, d) (eMul (c, d) (c, d))).2) := by
    unfold eMul; exact Prod.ext (by ring) (by ring)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hnm]; ring
  · unfold eMul eNorm; ring
  · rw [← hnm, ← hnm, hfac1]
  · rw [← hnm, ← hnm, hfac2]

end B15H_1
