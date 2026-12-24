import Mathlib.Tactic

/-!
# T-8367 companion: BLS12 G_2 4D GLS radix-z limb folding and psi-shift congruence

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R403J0`
proving `ECDLP.R403J0.H1`: for `r(z) = z^4 - z^2 + 1`,
`(k0 + k1 z + k2 z^2 + k3 z^3 + k4 z^4) -
 ((k0-k4) + k1 z + (k2+k4) z^2 + k3 z^3) = k4 r(z)` and
`(k0 + k1 z + k2 z^2 + k3 z^3) z -
 (-k3 + k0 z + (k1+k3) z^2 + k2 z^3) = k3 r(z)`.
-/

namespace ECDLP.R403J0

/-- BLS12 subgroup-order polynomial `r(z) = z^4 - z^2 + 1`. -/
def bls12R (z : ℤ) : ℤ := z ^ 4 - z ^ 2 + 1

/-- **T-8367 target theorem `ECDLP.R403J0.H1`**: exact 5-to-4 limb fold and
`psi`-shift identities modulo `r(z)`. -/
theorem H1 (k0 k1 k2 k3 k4 z : ℤ) :
    (k0 + k1 * z + k2 * z ^ 2 + k3 * z ^ 3 + k4 * z ^ 4) -
      ((k0 - k4) + k1 * z + (k2 + k4) * z ^ 2 + k3 * z ^ 3) =
        k4 * bls12R z ∧
    (k0 + k1 * z + k2 * z ^ 2 + k3 * z ^ 3) * z -
      (-k3 + k0 * z + (k1 + k3) * z ^ 2 + k2 * z ^ 3) =
        k3 * bls12R z := by
  constructor <;> (dsimp only [bls12R]; ring)

/-- Divisibility form: `r(z)` divides the folded/scaled difference, so the
folded and shifted 4-limb vectors are congruent to the original scalar modulo
`r(z)`. -/
theorem H1_dvd (k0 k1 k2 k3 k4 z : ℤ) :
    bls12R z ∣
      ((k0 + k1 * z + k2 * z ^ 2 + k3 * z ^ 3 + k4 * z ^ 4) -
        ((k0 - k4) + k1 * z + (k2 + k4) * z ^ 2 + k3 * z ^ 3)) ∧
    bls12R z ∣
      ((k0 + k1 * z + k2 * z ^ 2 + k3 * z ^ 3) * z -
        (-k3 + k0 * z + (k1 + k3) * z ^ 2 + k2 * z ^ 3)) := by
  refine ⟨⟨k4, ?_⟩, ⟨k3, ?_⟩⟩
  · simpa only [mul_comm] using (H1 k0 k1 k2 k3 k4 z).1
  · simpa only [mul_comm] using (H1 k0 k1 k2 k3 k4 z).2

end ECDLP.R403J0
