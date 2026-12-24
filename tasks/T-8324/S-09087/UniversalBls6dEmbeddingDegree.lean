import Mathlib.Tactic

/-!
# T-8324 companion: universal BLS-6d cyclotomic divisibility and easy-part factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R400J0`
proving `ECDLP.R400J0.H3`: for all `d : ℕ` and `z, q : ℤ`, with
`r = z^(2d) - z^d + 1` and `p = z + q*r`,
`r | (p^(2d) - p^d + 1)`,
`p^(6d) - 1 = (p^(3d) - 1)(p^d + 1)(p^(2d) - p^d + 1)`, and
`p^(3d) + 1 = (p^d + 1)(p^(2d) - p^d + 1)`.
-/

namespace ECDLP.R400J0

/-- BLS-6d subgroup-order cyclotomic polynomial `R_d(z) = z^(2d) - z^d + 1`. -/
def blsR (d : ℕ) (z : ℤ) : ℤ := z ^ (2 * d) - z ^ d + 1

/-- **T-8324 target theorem `ECDLP.R400J0.H3`**: universal cyclotomic
`Phi_{6d}(p)` divisibility and exact easy-part factorization for all `d : ℕ`. -/
theorem H3 (d : ℕ) (z q : ℤ) :
    let r : ℤ := z ^ (2 * d) - z ^ d + 1
    let p : ℤ := z + q * r
    r ∣ (p ^ (2 * d) - p ^ d + 1) ∧
    p ^ (6 * d) - 1 =
      (p ^ (3 * d) - 1) * (p ^ d + 1) * (p ^ (2 * d) - p ^ d + 1) ∧
    p ^ (3 * d) + 1 = (p ^ d + 1) * (p ^ (2 * d) - p ^ d + 1) := by
  intro r p
  have hsq : z ^ (2 * d) = (z ^ d) ^ 2 := by
    rw [show 2 * d = d + d by omega, pow_add, sq]
  have hmod : p ≡ z [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-q, ?_⟩
    dsimp only [p]
    ring
  have hd : p ^ d ≡ z ^ d [ZMOD r] := hmod.pow d
  have h2d : p ^ (2 * d) ≡ z ^ (2 * d) [ZMOD r] := hmod.pow (2 * d)
  have hdiff : p ^ (2 * d) - p ^ d + 1 ≡
      z ^ (2 * d) - z ^ d + 1 [ZMOD r] :=
    (h2d.sub hd).add (Int.ModEq.refl 1)
  have hzero : z ^ (2 * d) - z ^ d + 1 ≡ 0 [ZMOD r] := by
    rw [Int.modEq_zero_iff_dvd]
  have hdvd_phi : r ∣ (p ^ (2 * d) - p ^ d + 1) :=
    Int.modEq_zero_iff_dvd.mp (hdiff.trans hzero)
  have h2 : p ^ (2 * d) = (p ^ d) ^ 2 := by
    rw [show 2 * d = d + d by omega, pow_add, sq]
  have h3 : p ^ (3 * d) = (p ^ d) ^ 3 := by
    rw [show 3 * d = d + (2 * d) by omega, pow_add, h2]
    ring
  have h6 : p ^ (6 * d) = (p ^ d) ^ 6 := by
    rw [show 6 * d = (3 * d) + (3 * d) by omega, pow_add, h3]
    ring
  refine ⟨hdvd_phi, ?_, ?_⟩
  · rw [h6, h3, h2]
    ring
  · rw [h3, h2]
    ring

/-- Congruence form of minimal-degree cyclotomic condition:
`p^(2d) - p^d + 1 ≡ 0 (mod r)`. -/
theorem H3_phi_divisibility_modEq (d : ℕ) (z q : ℤ) :
    let r : ℤ := z ^ (2 * d) - z ^ d + 1
    let p : ℤ := z + q * r
    p ^ (2 * d) - p ^ d + 1 ≡ 0 [ZMOD r] := by
  intro r p
  exact Int.modEq_zero_iff_dvd.mpr (H3 d z q).1

end ECDLP.R400J0
