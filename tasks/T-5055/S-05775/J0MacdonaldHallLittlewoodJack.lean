import Mathlib.Tactic

/-!
# Macdonald, Hall-Littlewood, and Jack Symmetric Polynomials

Formalizes two-variable Macdonald `P_{(2)}(x, y; q, t)`, Hall-Littlewood
`P_{(2)}(x, y; t)`, and Jack `P_{(2)}^{(alpha)}(x, y)` symmetric polynomials,
proving exact specializations to Schur (`q = t`, `t = 0`, `alpha = 1`),
monomial (`t = 1`), elementary, and zonal (`alpha = 2`) polynomials,
plus exact symmetry and Pieri product identities.
-/

def hallLittlewood2 {K : Type} [Field K] (t x y : K) : K :=
  x ^ 2 + (1 - t) * x * y + y ^ 2

def jack2 {K : Type} [Field K] (alpha x y : K) : K :=
  x ^ 2 + (2 / (1 + alpha)) * x * y + y ^ 2

def macdonald2 {K : Type} [Field K] (q t x y : K) : K :=
  x ^ 2 + ((1 + q) * (1 - t) / (1 - q * t)) * x * y + y ^ 2

/-- Universal symmetry and Schur/monomial specializations of Hall-Littlewood `P_{(2)}(x, y; t)`. -/
theorem hall_littlewood_specializations {K : Type} [Field K] (t x y : K) :
    hallLittlewood2 t x y = hallLittlewood2 t y x ∧
    hallLittlewood2 0 x y = x ^ 2 + x * y + y ^ 2 ∧
    hallLittlewood2 1 x y = x ^ 2 + y ^ 2 ∧
    hallLittlewood2 (-1) x y = (x + y) ^ 2 := by
  refine ⟨by simp [hallLittlewood2]; ring, by simp [hallLittlewood2],
          by simp [hallLittlewood2], by simp [hallLittlewood2]; ring⟩

/-- Universal Jack `P_{(2)}^{(alpha)}` interpolates Schur (`alpha = 1`), zonal (`alpha = 2`),
    and elementary-square (`alpha = 0`) symmetric functions. -/
theorem jack_p2_specializations {K : Type} [Field K] [CharZero K] (alpha x y : K) :
    jack2 alpha x y = jack2 alpha y x ∧
    jack2 1 x y = x ^ 2 + x * y + y ^ 2 ∧
    jack2 2 x y = x ^ 2 + (2 / 3 : K) * x * y + y ^ 2 ∧
    jack2 0 x y = (x + y) ^ 2 := by
  refine ⟨by simp [jack2]; ring, by simp [jack2]; norm_num,
          by simp [jack2]; norm_num, by simp [jack2]; norm_num; ring⟩

/-- Universal Macdonald `P_{(2)}(x, y; q, t)` recovers Hall-Littlewood at `q = 0` and
    Schur at `q = t`! -/
theorem macdonald_p2_specializations {K : Type} [Field K] [CharZero K]
    (q t x y : K) (_hd : 1 - q * t ≠ 0) (ht2 : 1 - t ^ 2 ≠ 0) :
    macdonald2 q t x y = macdonald2 q t y x ∧
    macdonald2 0 t x y = hallLittlewood2 t x y ∧
    macdonald2 t t x y = x ^ 2 + x * y + y ^ 2 := by
  refine ⟨by simp [macdonald2]; ring, by simp [macdonald2, hallLittlewood2], ?_⟩
  simp only [macdonald2]
  have hfac : 1 - t * t = (1 - t) * (1 + t) := by ring
  have hne : (1 - t) * (1 + t) ≠ 0 := by rwa [← hfac, ← sq]
  rw [hfac]
  have h1 : (1 + t) * (1 - t) / ((1 - t) * (1 + t)) = 1 := by
    rw [mul_comm (1 + t) (1 - t)]; exact div_self hne
  rw [h1]; ring

/-- Universal Macdonald `q, t`-duality for `P_{(2)}` (`q -> q^{-1}, t -> t^{-1}` invariance!). -/
theorem macdonald_p2_inversion_invariant {K : Type} [Field K]
    (q t x y : K) (hq : q ≠ 0) (ht : t ≠ 0) (hd : 1 - q * t ≠ 0) :
    macdonald2 q⁻¹ t⁻¹ x y = macdonald2 q t x y := by
  simp only [macdonald2]
  have hqt : q * t * (q⁻¹ * t⁻¹) = 1 := by
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    calc q * t * (q⁻¹ * t⁻¹) = (q * q⁻¹) * (t * t⁻¹) := by ring
      _ = 1 * 1 := by rw [hqq, htt]
      _ = 1 := one_mul 1
  have hd' : 1 - q⁻¹ * t⁻¹ ≠ 0 := by
    intro hz
    apply hd
    have : q * t * (1 - q⁻¹ * t⁻¹) = 0 := by rw [hz, mul_zero]
    have h1 : q * t - 1 = 0 := by
      calc q * t - 1 = q * t - q * t * (q⁻¹ * t⁻¹) := by rw [hqt]
        _ = q * t * (1 - q⁻¹ * t⁻¹) := by ring
        _ = 0 := this
    calc 1 - q * t = -(q * t - 1) := by ring
      _ = -0 := by rw [h1]
      _ = 0 := neg_zero
  have hcoeff : (1 + q⁻¹) * (1 - t⁻¹) / (1 - q⁻¹ * t⁻¹) =
      (1 + q) * (1 - t) / (1 - q * t) := by
    have hqt0 : q * t ≠ 0 := mul_ne_zero hq ht
    have hnum : (1 + q⁻¹) * (1 - t⁻¹) = (q + 1) * (t - 1) / (q * t) := by
      field_simp [hq, ht]
    have hden : 1 - q⁻¹ * t⁻¹ = (q * t - 1) / (q * t) := by
      field_simp [hq, ht]
    have hqm : q * t - 1 ≠ 0 := fun hz => hd (by linear_combination -hz)
    rw [hnum, hden, div_div_div_cancel_right₀ hqt0, div_eq_div_iff hqm hd]
    ring
  rw [hcoeff]

/-- Universal two-variable Cauchy/Pieri identity `s_{(2)} * s_{(1)} = s_{(3)} + s_{(2,1)}`. -/
theorem schur_pieri_2_times_1 {R : Type} [CommRing R] (x y : R) :
    (x ^ 2 + x * y + y ^ 2) * (x + y) =
      (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) + (x * y * (x + y)) := by
  ring
