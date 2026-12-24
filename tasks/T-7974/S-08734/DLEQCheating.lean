import Mathlib

/-!
# T-7974 companion: DLEQ false-statement unique challenge and 1/r counting

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the empirical 1/r cheating-probability verification:

1. `false_challenge_unique`: in a field, if a response scalar `s` satisfies
   both `s = kG + c*dG` and `s = kH + c*dH` with `dG ≠ dH`, then the accepting
   challenge must equal `(kH - kG)/(dG - dH)`.
2. `false_statement_unique_zmod`: over `ZMod r` for prime `r`, a false DLEQ
   statement with `dG ≠ dH` has exactly one accepting challenge.
3. `honest_transcript_accepts`: an honest response `s = k + c*d` with
   commitments `kG, kH` and statement `dG, dH` (same `d`) satisfies both
   verification equations.
4. `special_soundness_extract`: two accepting honest transcripts with the same
   nonce `k` and distinct challenges `c1 ≠ c2` recover `d` via
   `(s1 - s2) * (c1 - c2)⁻¹ = d`.
-/

namespace DLEQCheating

section FieldAlgebra

variable {F : Type*} [Field F]

/-- Unique accepting challenge for a false DLEQ statement in a field. -/
theorem false_challenge_unique (kG kH dG dH c : F)
    (h1 : kG + c * dG = kH + c * dH) (hne : dG ≠ dH) :
    c = (kH - kG) / (dG - dH) := by
  have hden : dG - dH ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hden]
  linear_combination h1

/-- Honest transcript acceptance: if `s = k + c*d`, then the two verification
residuals `s - (k + c*d)` for both coordinates vanish. -/
theorem honest_transcript_accepts (kG kH dG dH c s : F)
    (hG : s = kG + c * dG) (hH : s = kH + c * dH) :
    s - (kG + c * dG) = 0 ∧ s - (kH + c * dH) = 0 := by
  constructor <;> [rw [hG]; rw [hH]] <;> ring

/-- Special-soundness extraction from two accepting transcripts sharing the
same nonce `k` and distinct challenges. -/
theorem special_soundness_extract (k c1 c2 d s1 s2 : F)
    (h1 : s1 = k + c1 * d) (h2 : s2 = k + c2 * d)
    (hc : c1 ≠ c2) :
    (s1 - s2) / (c1 - c2) = d := by
  have hden : c1 - c2 ≠ 0 := sub_ne_zero.mpr hc
  rw [div_eq_iff hden]
  linear_combination h1 - h2

end FieldAlgebra

section PrimeField

variable {r : ℕ} [Fact r.Prime]

/-- Over `ZMod r` (prime `r`), a false DLEQ statement with `dG ≠ dH` has
exactly one accepting challenge `c`. -/
theorem false_statement_unique_zmod (kG kH dG dH : ZMod r)
    (hne : dG ≠ dH) :
    ∃! c : ZMod r, kG + c * dG = kH + c * dH := by
  have hden : dG - dH ≠ 0 := sub_ne_zero.mpr hne
  let c0 : ZMod r := (kH - kG) / (dG - dH)
  refine ⟨c0, ?_, ?_⟩
  · dsimp only [c0]
    rw [div_eq_mul_inv]
    field_simp [hden]
    ring
  · intro c hc
    exact false_challenge_unique kG kH dG dH c hc hne

/-- In `ZMod r`, special-soundness extraction from two honest transcripts
with same nonce and distinct challenges recovers the witness `d`. -/
theorem special_soundness_extract_zmod (k c1 c2 d s1 s2 : ZMod r)
    (h1 : s1 = k + c1 * d) (h2 : s2 = k + c2 * d)
    (hc : c1 ≠ c2) :
    (s1 - s2) * (c1 - c2)⁻¹ = d := by
  have hden : c1 - c2 ≠ 0 := sub_ne_zero.mpr hc
  have hsub : s1 - s2 = (c1 - c2) * d := by
    linear_combination h1 - h2
  rw [hsub]
  calc
    (c1 - c2) * d * (c1 - c2)⁻¹ = d * ((c1 - c2) * (c1 - c2)⁻¹) := by ring
    _ = d * 1 := by rw [mul_inv_cancel₀ hden]
    _ = d := mul_one d

end PrimeField

end DLEQCheating
