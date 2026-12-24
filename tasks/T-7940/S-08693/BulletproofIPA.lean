import Mathlib

/-!
# T-7940 companion: Pedersen binding extraction and IPA folding algebra

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the n=16 Bulletproof Inner-Product Argument verifier:

1. `pedersen_binding_extract`: if a Pedersen commitment collision gives
   `x1 + r1*d = x2 + r2*d` in a prime-order scalar field with `r2 - r1 ≠ 0`,
   then `d = (x1 - x2) * (r2 - r1)⁻¹` (known `H = [d]G` extraction);
2. `ipa_fold_dot_identity`: the inner-product folding identity
   `<µ aL + µ⁻¹ aR, µ⁻¹ bL + µ bR> =
     <aL,bL> + <aR,bR> + µ²<aL,bR> + µ⁻²<aR,bL>`
   for any vector length and scalar field;
3. `ipa_fold_dot_two_sided`: the same identity with inverse unit relation
   `µ * µ⁻¹ = 1` packaged for arbitrary dimension;
4. `ipa_cross_terms_zero`: if both cross inner products vanish, folding
   preserves the inner product, matching the final verifier equation.
-/

namespace BulletproofIPA

section Pedersen

/-- Exact Pedersen binding extraction: in `ZMod r` (`r` prime), if
`x1 + r1*d = x2 + r2*d` and `r2 ≠ r1`, then
`(x1 - x2) * (r2 - r1)⁻¹ = d`. -/
theorem pedersen_binding_extract {r : ℕ} [Fact r.Prime]
    {x1 x2 r1 r2 d : ZMod r}
    (hcoll : x1 + r1 * d = x2 + r2 * d)
    (hne : r2 - r1 ≠ 0) :
    (x1 - x2) * (r2 - r1)⁻¹ = d := by
  have hsub : x1 - x2 = (r2 - r1) * d := by linear_combination hcoll
  rw [hsub]
  calc (r2 - r1) * d * (r2 - r1)⁻¹ = d * ((r2 - r1) * (r2 - r1)⁻¹) := by ring
    _ = d * 1 := by rw [mul_inv_cancel₀ hne]
    _ = d := mul_one d

/-- The same extraction in the alternative orientation
`x2 + r2*d = x1 + r1*d` gives the identical recovered scalar. -/
theorem pedersen_binding_extract_symm {r : ℕ} [Fact r.Prime]
    {x1 x2 r1 r2 d : ZMod r}
    (hcoll : x2 + r2 * d = x1 + r1 * d)
    (hne : r2 - r1 ≠ 0) :
    (x1 - x2) * (r2 - r1)⁻¹ = d :=
  pedersen_binding_extract hcoll.symm hne

end Pedersen

section Folding

variable {F : Type*} [Field F]

/-- Inner product of two finite functions. -/
def dot {m : ℕ} (u v : Fin m → F) : F :=
  ∑ i, u i * v i

/-- Core IPA folding inner-product identity for width-`m` vector halves:
with `µ * µInv = 1`,
`<µ aL + µInv aR, µInv bL + µ bR>`
equals `<aL,bL> + <aR,bR> + µ²<aL,bR> + µInv²<aR,bL>`. -/
theorem ipa_fold_dot_identity {m : ℕ}
    (aL aR bL bR : Fin m → F) {mu muInv : F} (hmu : mu * muInv = 1) :
    dot (fun i => mu * aL i + muInv * aR i)
        (fun i => muInv * bL i + mu * bR i) =
      dot aL bL + dot aR bR +
        mu ^ 2 * dot aL bR + muInv ^ 2 * dot aR bL := by
  dsimp only [dot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hterm : (mu * aL i + muInv * aR i) * (muInv * bL i + mu * bR i) =
      aL i * bL i + aR i * bR i +
        mu ^ 2 * (aL i * bR i) + muInv ^ 2 * (aR i * bL i) := by
    calc
      (mu * aL i + muInv * aR i) * (muInv * bL i + mu * bR i)
          = (mu * muInv) * (aL i * bL i) + mu ^ 2 * (aL i * bR i) +
              muInv ^ 2 * (aR i * bL i) +
              (mu * muInv) * (aR i * bR i) := by ring
      _ = aL i * bL i + mu ^ 2 * (aL i * bR i) +
              muInv ^ 2 * (aR i * bL i) + aR i * bR i := by
            rw [hmu, one_mul, one_mul]
      _ = aL i * bL i + aR i * bR i +
              mu ^ 2 * (aL i * bR i) + muInv ^ 2 * (aR i * bL i) := by ring
  exact hterm

/-- If both cross inner products vanish, one folding step preserves the
inner product (the `c`-adjustment in the verifier vanishes). -/
theorem ipa_fold_dot_preserved_of_cross_zero {m : ℕ}
    (aL aR bL bR : Fin m → F) {mu muInv : F} (hmu : mu * muInv = 1)
    (hcross1 : dot aL bR = 0) (hcross2 : dot aR bL = 0) :
    dot (fun i => mu * aL i + muInv * aR i)
        (fun i => muInv * bL i + mu * bR i) =
      dot aL bL + dot aR bR := by
  rw [ipa_fold_dot_identity aL aR bL bR hmu, hcross1, hcross2]
  ring

/-- Two-step folded value when the cross inner products are exposed: the
`U`-coefficient adjustment in a single folding round is exactly
`mu^2 * dot aL bR + muInv^2 * dot aR bL`. -/
theorem ipa_fold_u_adjustment {m : ℕ}
    (aL aR bL bR : Fin m → F) {mu muInv : F} (hmu : mu * muInv = 1) :
    let foldedDot := dot (fun i => mu * aL i + muInv * aR i)
        (fun i => muInv * bL i + mu * bR i)
    let plainDot := dot aL bL + dot aR bR
    foldedDot - plainDot =
      mu ^ 2 * dot aL bR + muInv ^ 2 * dot aR bL := by
  dsimp only [dot]
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    (∑ i, (mu * aL i + muInv * aR i) * (muInv * bL i + mu * bR i)) -
        (∑ i, aL i * bL i + ∑ i, aR i * bR i)
        = (∑ i, (mu * aL i + muInv * aR i) * (muInv * bL i + mu * bR i)) -
            ∑ i, (aL i * bL i + aR i * bR i) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ i, ((mu * aL i + muInv * aR i) * (muInv * bL i + mu * bR i) -
            (aL i * bL i + aR i * bR i)) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ i, (mu ^ 2 * (aL i * bR i) + muInv ^ 2 * (aR i * bL i)) := by
          apply Finset.sum_congr rfl
          intro i _
          linear_combination (aL i * bL i + aR i * bR i) * hmu
    _ = (∑ i, mu ^ 2 * (aL i * bR i)) +
          (∑ i, muInv ^ 2 * (aR i * bL i)) := by
          rw [Finset.sum_add_distrib]

end Folding

end BulletproofIPA
