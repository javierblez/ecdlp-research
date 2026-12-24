import Mathlib.Tactic

/-!
# T-8280 companion: Scott's BLS12 G2 Frobenius check congruence and gcd(z, r(z)) = 1

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R396J0`
proving `ECDLP.R396J0.H3`: for BLS12 `r(z) = z^4 - z^2 + 1`,
`r(z) - z^2*(z^2 - 1) = 1` (hence `gcd(z, r(z)) = 1`), and
`r(z) | (p - z) -> r(z) | (p^4 - p^2 + 1)` (the algebraic foundation of
Scott's fast G2 check `psi(Q) = [z] Q`).
-/

namespace ECDLP.R396J0

/-- BLS12 prime subgroup order polynomial `r(z) = z^4 - z^2 + 1`. -/
def bls12R (z : ℤ) : ℤ := z ^ 4 - z ^ 2 + 1

/-- **T-8280 target theorem `ECDLP.R396J0.H3`**: exact Bezout identity for
`gcd(z, r(z)) = 1` and Frobenius congruence `p = z mod r` implying
`r | Phi_12(p) = p^4 - p^2 + 1`. -/
theorem H3 (z p : ℤ) (h : bls12R z ∣ (p - z)) :
    bls12R z - z ^ 2 * (z ^ 2 - 1) = 1 ∧
    bls12R z ∣ (p ^ 4 - p ^ 2 + 1) := by
  constructor
  · dsimp only [bls12R]
    ring
  · rcases h with ⟨q, hq⟩
    have hmod : p ≡ z [ZMOD bls12R z] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-q, ?_⟩
      linear_combination -hq
    have h4 : p ^ 4 ≡ z ^ 4 [ZMOD bls12R z] := hmod.pow 4
    have h2 : p ^ 2 ≡ z ^ 2 [ZMOD bls12R z] := hmod.pow 2
    have hdiff : p ^ 4 - p ^ 2 + 1 ≡ z ^ 4 - z ^ 2 + 1 [ZMOD bls12R z] :=
      (h4.sub h2).add (Int.ModEq.refl 1)
    have hzero : z ^ 4 - z ^ 2 + 1 ≡ 0 [ZMOD bls12R z] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_refl (bls12R z)
    exact Int.modEq_zero_iff_dvd.mp (hdiff.trans hzero)

/-- Coprimality `gcd(z, r(z)) = 1` extracted from the Bezout identity. -/
theorem isCoprime_r_z (z : ℤ) : IsCoprime (bls12R z) z := by
  refine ⟨1, -(z ^ 3 - z), ?_⟩
  dsimp only [bls12R]
  ring

/-- Equivalence corollary: `r(z) | (p - z) -> r(z) | (p^4 - p^2 + 1)`. -/
theorem frobenius_phi12_divisibility (z p : ℤ) (h : bls12R z ∣ (p - z)) :
    bls12R z ∣ (p ^ 4 - p ^ 2 + 1) :=
  (H3 z p h).2

end ECDLP.R396J0
