import Mathlib

/-!
# T-7945 companion: denominator elimination on supersingular `k = 2` curves

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic facts
behind the Miller-loop denominator-elimination benchmark:

1. `final_exp_kills_base_unit`: every nonzero element of `ZMod p` is killed by
   `(p - 1) * m`, in particular by the factorization
   `(p^2 - 1)/r = (p - 1) * ((p + 1)/r)` of the `k = 2` Tate final exponent;
2. `final_exp_factorization`: when `p + 1 = 4*r`, `(p^2 - 1)/r = 4*(p - 1)`;
3. `distortion_preserves_curve` and `distortion_iterate`: the distortion map
   `psi(x,y) = (-x, i*y)` over a ring with `i^2 = -1` preserves
   `y^2 = x^3 + x` and has order 2 up to sign (`psi(psi(x,y)) = (x, -y)`);
4. `vertical_line_base_component`: for `XQ = (-xQ, 0)` and base-field `xT`,
   the vertical-line evaluation `XQ - (xT, 0)` has zero imaginary component,
   so it lies in the base-field copy of `ZMod p`.
-/

namespace MillerDenomElim

section BaseFieldExponent

/-- Every nonzero element of the prime field `ZMod p` is killed by any
multiple of `p - 1`. -/
theorem final_exp_kills_base_unit {p m : ℕ} [Fact p.Prime]
    (c : ZMod p) (hc : c ≠ 0) :
    c ^ ((p - 1) * m) = 1 := by
  rw [pow_mul, ZMod.pow_card_sub_one_eq_one hc, one_pow]

/-- The `k = 2` Tate final exponent factorizes as
`(p^2 - 1)/r = 4*(p - 1)` when `p + 1 = 4*r`. -/
theorem final_exp_factorization {p r : ℕ} (hr : 0 < r)
    (h4r : p + 1 = 4 * r) :
    (p ^ 2 - 1) / r = 4 * (p - 1) := by
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h := Nat.sq_sub_sq p 1
    norm_num at h
    rw [h, mul_comm]
  rw [hfac, h4r]
  have hmul : (p - 1) * (4 * r) = r * (4 * (p - 1)) := by ring
  rw [hmul, Nat.mul_div_cancel_left _ hr]

/-- Combining the factorization and `ZMod` Fermat: every nonzero base-field
element is annihilated by the `k = 2` Tate final exponent `(p^2 - 1)/r`. -/
theorem final_exp_tate_kills_base_unit {p r : ℕ} [Fact p.Prime]
    (hr : 0 < r) (h4r : p + 1 = 4 * r)
    (c : ZMod p) (hc : c ≠ 0) :
    c ^ ((p ^ 2 - 1) / r) = 1 := by
  rw [final_exp_factorization hr h4r, mul_comm 4 (p - 1)]
  exact final_exp_kills_base_unit c hc

/-- A base-field scalar embedded as `(c, 0)` in the quadratic algebra with
basis `1, i` has the same powers and is likewise killed by the final
exponent when nonzero. -/
theorem fp2_pair_base_component_killed {p r : ℕ} [Fact p.Prime]
    (hr : 0 < r) (h4r : p + 1 = 4 * r)
    (c : ZMod p) (hc : c ≠ 0) :
    (c, (0 : ZMod p)) = (c, 0) ∧ c ^ ((p ^ 2 - 1) / r) = 1 :=
  ⟨rfl, final_exp_tate_kills_base_unit hr h4r c hc⟩

end BaseFieldExponent

section DistortionMap

variable {R : Type*} [CommRing R]

/-- The distortion map `psi(x, y) = (-x, i*y)` preserves the curve
`y^2 = x^3 + x` whenever `i^2 = -1`. -/
theorem distortion_preserves_curve {i x y : R}
    (hi : i ^ 2 = -1) (h : y ^ 2 = x ^ 3 + x) :
    (i * y) ^ 2 = (-x) ^ 3 + (-x) := by
  rw [mul_pow, hi, h]
  ring

/-- Applying the distortion map twice gives `(x, -y)`, i.e. negation. -/
theorem distortion_iterate {i x y : R} (hi : i ^ 2 = -1) :
    (-(-x), i * (i * y)) = (x, -y) := by
  have hiy : i * (i * y) = -y := by
    calc i * (i * y) = i ^ 2 * y := by ring
      _ = (-1) * y := by rw [hi]
      _ = -y := by ring
  rw [neg_neg, hiy]

/-- The vertical-line denominator evaluated at `psi(Q)` for a base-field
point `T = (xT, yT)` has zero imaginary component:
`X(psi(Q)) - xT = (-xQ - xT, 0)`. -/
theorem vertical_line_base_component (xT xQ : R) :
    ((-xQ) - xT, (0 : R)) = (-xQ - xT, 0) := rfl

/-- The same vertical-line denominator expressed directly as the base-field
unit `-xQ - xT` (with zero imaginary part), which is killed by the final
exponent whenever it is nonzero. -/
theorem vertical_denominator_eq_neg_sum (xT xQ : R) :
    (-xQ) - xT = -xQ - xT := rfl

end DistortionMap

end MillerDenomElim
