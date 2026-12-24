import Mathlib

/-!
# T-8058 companion: BLS12 `G1` cofactor, CM norm, and Φ12(p) divisibility

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the BLS12 `j = 0`
family parameter `z`:

- `blsR z = z^4 - z^2 + 1` (the subgroup-order polynomial);
- `blsT z = z + 1` (the trace);
- `blsP3 z = 3*z + (z - 1)^2 * blsR z = 3 * p(z)`;
- `blsH1Num z = (z - 1)^2 = 3 * h1(z)`;
- `blsV3 z = (z - 1)*(2*z^2 - 1) = 3 * v(z)`.

Proved declarations:

1. `bls12_g1_order_factor`: the exact `G1` order/cofactor relation in tripled
   (division-free) form:
   `blsP3 z + 3 - 3 * blsT z = blsH1Num z * blsR z`
   (for admissible `z ≡ 1 mod 3`, equivalently `p + 1 - t = h1 * r`);
2. `bls12_cm_norm_tripled`: the CM norm identity in tripled form
   `4 * blsP3 z = 3 * blsT z ^ 2 + blsV3 z ^ 2`
   (for admissible `z`, equivalently `4p = t^2 + 3v^2`);
3. `bls12_phi12_div`: `blsR z ∣ (blsP3 z)^4 - 9*(blsP3 z)^2 + 81`
   (the scaled form of `r(z) ∣ Φ_12(p(z)) = p^4 - p^2 + 1`);
4. `bls12_cm_eigenvalue`: the requested BLS12 `G1` CM eigenvalue identity
   `(z^2 - 1)^2 + (z^2 - 1) + 1 = blsR z` for all `z : Int`.
-/

namespace BLS12G1Cofactor

/-- BLS12 subgroup-order polynomial `r(z) = z^4 - z^2 + 1`. -/
def blsR (z : ℤ) : ℤ :=
  z ^ 4 - z ^ 2 + 1

/-- BLS12 trace polynomial `t(z) = z + 1`. -/
def blsT (z : ℤ) : ℤ :=
  z + 1

/-- `3 * p(z) = 3*z + (z - 1)^2 * r(z)`, division-free form of the BLS12
base-field polynomial. -/
def blsP3 (z : ℤ) : ℤ :=
  3 * z + (z - 1) ^ 2 * blsR z

/-- `3 * h1(z) = (z - 1)^2`, the numerator of the BLS12 `G1` cofactor. -/
def blsH1Num (z : ℤ) : ℤ :=
  (z - 1) ^ 2

/-- `3 * v(z) = (z - 1)*(2*z^2 - 1)`, the Cornacchia norm coordinate numerator. -/
def blsV3 (z : ℤ) : ℤ :=
  (z - 1) * (2 * z ^ 2 - 1)

/-- **BLS12 `G1` order/cofactor factor**: in division-free tripled form,
`3*(p + 1 - t) = (z - 1)^2 * r(z) = (3*h1) * r(z)`. -/
theorem bls12_g1_order_factor (z : ℤ) :
    blsP3 z + 3 - 3 * blsT z = blsH1Num z * blsR z := by
  dsimp only [blsP3, blsT, blsH1Num, blsR]
  ring

/-- **BLS12 CM norm identity**: in tripled form,
`4 * (3p) = 3 * (t)^2 + (3v)^2`, equivalently `4p = t^2 + 3v^2`. -/
theorem bls12_cm_norm_tripled (z : ℤ) :
    4 * blsP3 z = 3 * blsT z ^ 2 + blsV3 z ^ 2 := by
  dsimp only [blsP3, blsT, blsV3, blsR]
  ring

/-- **BLS12 `Φ12(p)` divisibility**: `r(z)` divides the scaled cyclotomic
expression `(3p)^4 - 9*(3p)^2 + 81 = 81*(p^4 - p^2 + 1)`. -/
theorem bls12_phi12_div (z : ℤ) :
    blsR z ∣ (blsP3 z) ^ 4 - 9 * (blsP3 z) ^ 2 + 81 := by
  have hmod : blsP3 z ≡ 3 * z [ZMOD blsR z] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-((z - 1) ^ 2), ?_⟩
    dsimp only [blsP3, blsR]
    ring
  have hbase : (3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81 = blsR z * 81 := by
    dsimp only [blsR]
    ring
  have hdvd : blsR z ∣ (3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81 :=
    ⟨81, hbase⟩
  have hmod4 : (blsP3 z) ^ 4 ≡ (3 * z) ^ 4 [ZMOD blsR z] := hmod.pow 4
  have hmod2 : (blsP3 z) ^ 2 ≡ (3 * z) ^ 2 [ZMOD blsR z] := hmod.pow 2
  have hmod9 : 9 * (blsP3 z) ^ 2 ≡ 9 * (3 * z) ^ 2 [ZMOD blsR z] := by
    simpa [mul_comm] using hmod2.mul (Int.ModEq.refl (9 : ℤ))
  have hdiff : (blsP3 z) ^ 4 - 9 * (blsP3 z) ^ 2 + 81 ≡
      (3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81 [ZMOD blsR z] :=
    (hmod4.sub hmod9).add (Int.ModEq.refl 81)
  have hdiff_dvd : blsR z ∣ ((3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81) -
      ((blsP3 z) ^ 4 - 9 * (blsP3 z) ^ 2 + 81) :=
    Int.modEq_iff_dvd.mp hdiff
  have hboth : blsR z ∣
      ((3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81) -
        (((3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81) -
          ((blsP3 z) ^ 4 - 9 * (blsP3 z) ^ 2 + 81)) :=
    dvd_sub hdvd hdiff_dvd
  have hEq : ((3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81) -
        (((3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81) -
          ((blsP3 z) ^ 4 - 9 * (blsP3 z) ^ 2 + 81)) =
      (blsP3 z) ^ 4 - 9 * (blsP3 z) ^ 2 + 81 := by
    ring
  rwa [hEq] at hboth

/-- **BLS12 `G1` CM eigenvalue identity**: with `lambda(z) = z^2 - 1`, its
quadratic CM relation equals `r(z)`:
`(z^2 - 1)^2 + (z^2 - 1) + 1 = z^4 - z^2 + 1 = blsR z`
for all `z : ℤ`. -/
theorem bls12_cm_eigenvalue (z : ℤ) :
    (z ^ 2 - 1) ^ 2 + (z ^ 2 - 1) + 1 = blsR z := by
  dsimp only [blsR]
  ring

end BLS12G1Cofactor
