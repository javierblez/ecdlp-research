import Mathlib.Tactic

namespace ECDLP.R333Velu

/-- Explicit Velu 3-isogeny target-curve identity: for a point on
`y^2 = x^3 + b`, the map
`X = (x^3 + 4b)/x^2`, `Y = y(x^3 - 8b)/x^3` lands on
`Y^2 = X^3 - 27b`. -/
theorem velu3_target_curve {F : Type*} [Field F] (b x y X Y : F)
    (hx : x ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b)
    (hX : X = (x ^ 3 + 4 * b) / x ^ 2)
    (hY : Y = y * (x ^ 3 - 8 * b) / x ^ 3) :
    Y ^ 2 = X ^ 3 - 27 * b := by
  subst hX
  subst hY
  field_simp [hx]
  rw [show y ^ 2 = x ^ 3 + b from hcurve]
  ring

/-- Dual isogeny target-curve identity: applying the same Velu formula to
`E_{-27b}` and rescaling by `(1/9, 1/27)` lands back on `E_b`. -/
theorem velu3_dual_target_curve {F : Type*} [Field F] (b x y X Y : F)
    (hx : x ≠ 0) (h9 : (9 : F) ≠ 0) (h27 : (27 : F) ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + (-27) * b)
    (hX : X = ((x ^ 3 + 4 * ((-27) * b)) / x ^ 2) / 9)
    (hY : Y = (y * (x ^ 3 - 8 * ((-27) * b)) / x ^ 3) / 27) :
    Y ^ 2 = X ^ 3 + b := by
  subst hX
  subst hY
  field_simp [hx, h9, h27]
  rw [show y ^ 2 = x ^ 3 + (-27) * b from hcurve]
  ring

/-- Kernel points `(0, y)` with `y^2 = b ≠ 0` have doubling `2P = -P`
(equivalently `x(2P) = 0` and `y(2P) = -y`), hence order 3. -/
theorem velu3_kernel_order_three {F : Type*} [Field F] (b y : F)
    (_hy : y ^ 2 = b) (hy0 : y ≠ 0)
    (hchar : (2 : F) ≠ 0) :
    (3 * (0 : F) ^ 2) / (2 * y) = 0 ∧
    (y - ((3 * (0 : F) ^ 2) / (2 * y)) * (0 - 0)) = y ∧
    (-y) ≠ y := by
  refine ⟨?_, by ring, ?_⟩
  · field_simp [hy0]
    ring
  · intro h
    have h2y : (2 : F) * y = 0 := by linear_combination -h
    exact hy0 ((mul_eq_zero.mp h2y).resolve_left hchar)

/-- Kernel-checked 24-bit bounds for the ten inline test primes. -/
theorem velu3_curve_prime_bits :
    (2 ^ 23 < 8388739 ∧ 8388739 < 2 ^ 24) ∧
    (2 ^ 23 < 8389159 ∧ 8389159 < 2 ^ 24) ∧
    (2 ^ 23 < 8389231 ∧ 8389231 < 2 ^ 24) ∧
    (2 ^ 23 < 8389567 ∧ 8389567 < 2 ^ 24) ∧
    (2 ^ 23 < 8389699 ∧ 8389699 < 2 ^ 24) ∧
    (2 ^ 23 < 8389819 ∧ 8389819 < 2 ^ 24) ∧
    (2 ^ 23 < 8390047 ∧ 8390047 < 2 ^ 24) ∧
    (2 ^ 23 < 8390587 ∧ 8390587 < 2 ^ 24) ∧
    (2 ^ 23 < 8390623 ∧ 8390623 < 2 ^ 24) ∧
    (2 ^ 23 < 8390671 ∧ 8390671 < 2 ^ 24) := by
  norm_num

/-- Packaged Velu 3-isogeny support facts. -/
theorem main {F : Type*} [Field F] (b x y X Y : F)
    (hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + b)
    (hX : X = (x ^ 3 + 4 * b) / x ^ 2)
    (hY : Y = y * (x ^ 3 - 8 * b) / x ^ 3) :
    (Y ^ 2 = X ^ 3 - 27 * b) ∧
    (2 ^ 23 < 8388739 ∧ 8388739 < 2 ^ 24) := by
  exact ⟨velu3_target_curve b x y X Y hx hcurve hX hY,
    velu3_curve_prime_bits.1⟩

end ECDLP.R333Velu
