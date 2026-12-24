import Mathlib.Tactic

/-!
# T-8201 companion: BLS48 Phi_48(p) divisibility and easy-part factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R390J0`
proving `ECDLP.R390J0.H3`: for `r = z^16 - z^8 + 1` and `p = z + q*r`,
prove `r ∣ (p^16 - p^8 + 1)` and the easy-part factorization
`p^48 - 1 = (p^24 - 1)*(p^8 + 1)*(p^16 - p^8 + 1)`.
-/

namespace ECDLP.R390J0

/-- **T-8201 target theorem `ECDLP.R390J0.H3`**: `Phi_48(p) = p^16 - p^8 + 1`
divisibility by `r` and the easy-part factorization of `p^48 - 1`. -/
theorem H3 (z q : ℤ) :
    let r : ℤ := z ^ 16 - z ^ 8 + 1
    let p : ℤ := z + q * r
    r ∣ (p ^ 16 - p ^ 8 + 1) ∧
    p ^ 48 - 1 = (p ^ 24 - 1) * (p ^ 8 + 1) * (p ^ 16 - p ^ 8 + 1) := by
  intro r p
  constructor
  · have hmod : p ≡ z [ZMOD r] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-q, ?_⟩
      dsimp only [p]
      ring
    have h16 : p ^ 16 ≡ z ^ 16 [ZMOD r] := hmod.pow 16
    have h8 : p ^ 8 ≡ z ^ 8 [ZMOD r] := hmod.pow 8
    have hdiff : p ^ 16 - p ^ 8 + 1 ≡ z ^ 16 - z ^ 8 + 1 [ZMOD r] :=
      (h16.sub h8).add (Int.ModEq.refl 1)
    have hzero : z ^ 16 - z ^ 8 + 1 ≡ 0 [ZMOD r] := by
      rw [Int.modEq_zero_iff_dvd]
    exact Int.modEq_zero_iff_dvd.mp (hdiff.trans hzero)
  · have hpow48 : p ^ 48 = (p ^ 24) ^ 2 := by
      rw [show (48 : ℕ) = 24 * 2 by norm_num, pow_mul]
    have hfac1 : (p ^ 24) ^ 2 - 1 = (p ^ 24 - 1) * (p ^ 24 + 1) := by
      generalize h : p ^ 24 = a
      ring
    have hfac2 : (p ^ 8 + 1) * (p ^ 16 - p ^ 8 + 1) = p ^ 24 + 1 := by
      have h16 : p ^ 16 = (p ^ 8) ^ 2 := by
        rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul]
      have h24 : p ^ 24 = (p ^ 8) ^ 3 := by
        rw [show (24 : ℕ) = 8 * 3 by norm_num, pow_mul]
      rw [h16, h24]
      generalize h : p ^ 8 = u
      ring
    calc
      p ^ 48 - 1 = (p ^ 24) ^ 2 - 1 := by rw [hpow48]
      _ = (p ^ 24 - 1) * (p ^ 24 + 1) := hfac1
      _ = (p ^ 24 - 1) * ((p ^ 8 + 1) * (p ^ 16 - p ^ 8 + 1)) := by
        rw [hfac2]
      _ = (p ^ 24 - 1) * (p ^ 8 + 1) * (p ^ 16 - p ^ 8 + 1) :=
        (mul_assoc _ _ _).symm

end ECDLP.R390J0
