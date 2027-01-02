import Mathlib.Tactic

/-!
# R1151 Step 1: Maurer CDH-Oracle Rational-Map Evaluation Modulo `r`
(`ECDLP.R1151.H1`)

Target setting: general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) with
prime-order subgroup `<P>` of order `r`.

Given a rational map evaluation `z = a x y + b x + c y + d (mod r)`, an
oracle reply `z_hat ≡ z (mod r)`, and an invertible denominator
`w w_inv ≡ 1 (mod r)`, `H1` proves exact preservation of the rational-map
evaluation and denominator clearing:

* `r ∣ (z_hat w_inv - (a x y + b x + c y + d) w_inv)`;
* `r ∣ (w (z_hat w_inv) - (a x y + b x + c y + d))`.

This is a pure integer divisibility lemma applying to every prime-order
subgroup of every admissible curve.  Evidence status: **proved** algebraic
reduction step (Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1151

/-- `ECDLP.R1151.H1`: Maurer CDH-oracle rational-map evaluation
preservation modulo `r`. -/
theorem H1 (r a b c d x y z z_hat w w_inv : Int)
    (h_eval : r ∣ z - (a * x * y + b * x + c * y + d))
    (h_oracle : r ∣ z_hat - z)
    (h_den : r ∣ w * w_inv - 1) :
    r ∣ z_hat * w_inv - (a * x * y + b * x + c * y + d) * w_inv ∧
      r ∣ w * (z_hat * w_inv) - (a * x * y + b * x + c * y + d) := by
  set P : Int := a * x * y + b * x + c * y + d with hP
  have hZ : r ∣ z_hat - P := by
    have hid : z_hat - P = (z_hat - z) + (z - P) := by ring
    rw [hid]
    exact dvd_add h_oracle h_eval
  refine ⟨?_, ?_⟩
  · have hid : z_hat * w_inv - P * w_inv = (z_hat - P) * w_inv := by ring
    rw [hid]
    exact dvd_mul_of_dvd_left hZ w_inv
  · have hterm : r ∣ (w * w_inv - 1) * z_hat :=
      dvd_mul_of_dvd_left h_den z_hat
    have hsum := dvd_add hterm hZ
    have hid : w * (z_hat * w_inv) - P =
        (w * w_inv - 1) * z_hat + (z_hat - P) := by ring
    rw [hid]
    exact hsum

/-- Alias `main` for `ECDLP.R1151.H1`. -/
theorem main (r a b c d x y z z_hat w w_inv : Int)
    (h_eval : r ∣ z - (a * x * y + b * x + c * y + d))
    (h_oracle : r ∣ z_hat - z)
    (h_den : r ∣ w * w_inv - 1) :
    r ∣ z_hat * w_inv - (a * x * y + b * x + c * y + d) * w_inv ∧
      r ∣ w * (z_hat * w_inv) - (a * x * y + b * x + c * y + d) :=
  H1 r a b c d x y z z_hat w w_inv h_eval h_oracle h_den

end R1151
end ECDLP
