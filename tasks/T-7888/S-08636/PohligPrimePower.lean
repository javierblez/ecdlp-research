import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pohlig-Hellman Prime-Power Lifting, Bézout CRT & Complexity Collapse (`T-7888` / `R989`)

Formalizes:
1. `ph_prime_power_lift`: exact `ℓ`-adic digit projection
   `ℓ^(e - 1 - j) * (k - k_lo) ≡ ℓ^(e - 1) * d_j (mod ℓ^e)` in `ℤ`, `ZMod (ℓ^e)`,
   and in any `AddCommGroup G` with `addOrderOf P = ℓ^e`, plus digit uniqueness.
2. `ph_crt_recombine`: Bézout CRT recombination `x = r₁ * v * m₂ + r₂ * u * m₁`
   satisfying `m₁ ∣ (x - r₁)` and `m₂ ∣ (x - r₂)`.
3. `ph_crt_unique`: CRT uniqueness modulo `m₁ * m₂` (from Bézout or `Nat.Coprime`,
   both as divisibility in `ℤ` and exact uniqueness in `[0, m₁ * m₂)`).
4. `ph_cubic_collapse`: `9 * ℓ < ℓ ^ 3` for all `ℓ ≥ 4`.
5. `ph_general_collapse`: inductive proof of `e ^ 2 * ℓ < ℓ ^ e` for all `e ≥ 3`
   and `ℓ ≥ 4`, with real `e * √ℓ < √(ℓ^e)` corollary showing exponential speedup
   of `ℓ`-adic lifting on prime-power subgroups over naive `O(√(ℓ^e))` generic search.
-/

namespace ECDLP.R989

section PrimePowerLift

/-- Exponent identity `e - 1 - j + j = e - 1` for `j < e`. -/
private theorem sub_one_sub_add (e j : ℕ) (hj : j < e) :
    e - 1 - j + j = e - 1 := by
  omega

/-- Exponent identity `e - 1 - j + (j + 1) = e` for `j < e`. -/
private theorem sub_one_sub_add_succ (e j : ℕ) (hj : j < e) :
    e - 1 - j + (j + 1) = e := by
  omega

/-- Exact `ℓ`-adic prime-power lifting identity in `ℤ`:
if `k = k_lo + d_j * ℓ^j + q_hi * ℓ^(j + 1)` with `j < e`, then
`(ℓ^e : ℤ) ∣ (ℓ^(e - 1 - j) * (k - k_lo) - ℓ^(e - 1) * d_j)`. -/
theorem ph_prime_power_lift (ℓ e j : ℕ) (hj : j < e) (k k_lo d_j q_hi : ℤ)
    (hk : k = k_lo + d_j * (ℓ : ℤ) ^ j + q_hi * (ℓ : ℤ) ^ (j + 1)) :
    ((ℓ : ℤ) ^ e) ∣ ((ℓ : ℤ) ^ (e - 1 - j) * (k - k_lo) - (ℓ : ℤ) ^ (e - 1) * d_j) := by
  refine ⟨q_hi, ?_⟩
  have h1 : (ℓ : ℤ) ^ (e - 1 - j) * (ℓ : ℤ) ^ j = (ℓ : ℤ) ^ (e - 1) := by
    rw [← pow_add, sub_one_sub_add e j hj]
  have h2 : (ℓ : ℤ) ^ (e - 1 - j) * (ℓ : ℤ) ^ (j + 1) = (ℓ : ℤ) ^ e := by
    rw [← pow_add, sub_one_sub_add_succ e j hj]
  subst hk
  calc
    (ℓ : ℤ) ^ (e - 1 - j) * (k_lo + d_j * (ℓ : ℤ) ^ j + q_hi * (ℓ : ℤ) ^ (j + 1) - k_lo) -
        (ℓ : ℤ) ^ (e - 1) * d_j
      = ((ℓ : ℤ) ^ (e - 1 - j) * (ℓ : ℤ) ^ j) * d_j +
          ((ℓ : ℤ) ^ (e - 1 - j) * (ℓ : ℤ) ^ (j + 1)) * q_hi - (ℓ : ℤ) ^ (e - 1) * d_j := by
        ring
    _ = (ℓ : ℤ) ^ (e - 1) * d_j + (ℓ : ℤ) ^ e * q_hi - (ℓ : ℤ) ^ (e - 1) * d_j := by
        rw [h1, h2]
    _ = (ℓ : ℤ) ^ e * q_hi := by ring

/-- `ZMod (ℓ^e)` congruence form of `ph_prime_power_lift`. -/
theorem ph_prime_power_lift_zmod (ℓ e j : ℕ) (hj : j < e) (k k_lo d_j q_hi : ℤ)
    (hk : k = k_lo + d_j * (ℓ : ℤ) ^ j + q_hi * (ℓ : ℤ) ^ (j + 1)) :
    (((ℓ : ℤ) ^ (e - 1 - j) * (k - k_lo) : ℤ) : ZMod (ℓ ^ e)) =
      (((ℓ : ℤ) ^ (e - 1) * d_j : ℤ) : ZMod (ℓ ^ e)) := by
  have hdvd := ph_prime_power_lift ℓ e j hj k k_lo d_j q_hi hk
  have hdvd' : ((ℓ ^ e : ℕ) : ℤ) ∣ ((ℓ : ℤ) ^ (e - 1 - j) * (k - k_lo) - (ℓ : ℤ) ^ (e - 1) * d_j) := by
    simpa [Nat.cast_pow] using hdvd
  have hz : (((ℓ : ℤ) ^ (e - 1 - j) * (k - k_lo) - (ℓ : ℤ) ^ (e - 1) * d_j : ℤ) : ZMod (ℓ ^ e)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd'
  rw [Int.cast_sub] at hz
  exact sub_eq_zero.mp hz

/-- Group-element `ℓ`-adic digit projection in any `AddCommGroup G`:
if `addOrderOf P = ℓ^e`, `Q = k • P`, and `k = k_lo + d_j * ℓ^j + q_hi * ℓ^(j + 1)` with `j < e`,
then `(ℓ^(e - 1 - j) : ℤ) • (Q - k_lo • P) = d_j • ((ℓ^(e - 1) : ℤ) • P)`. -/
theorem ph_prime_power_lift_group {G : Type*} [AddCommGroup G]
    (P Q : G) (ℓ e j : ℕ) (hj : j < e)
    (hord : addOrderOf P = ℓ ^ e) (k k_lo d_j q_hi : ℤ)
    (hQ : Q = k • P)
    (hk : k = k_lo + d_j * (ℓ : ℤ) ^ j + q_hi * (ℓ : ℤ) ^ (j + 1)) :
    ((ℓ : ℤ) ^ (e - 1 - j)) • (Q - k_lo • P) = d_j • (((ℓ : ℤ) ^ (e - 1)) • P) := by
  have hdvd := ph_prime_power_lift ℓ e j hj k k_lo d_j q_hi hk
  have hdvd_ord : (addOrderOf P : ℤ) ∣ ((ℓ : ℤ) ^ (e - 1 - j) * (k - k_lo) - (ℓ : ℤ) ^ (e - 1) * d_j) := by
    rw [hord]
    simpa [Nat.cast_pow] using hdvd
  have hzero : (((ℓ : ℤ) ^ (e - 1 - j) * (k - k_lo) - (ℓ : ℤ) ^ (e - 1) * d_j)) • P = 0 :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mp hdvd_ord
  have heq : ((ℓ : ℤ) ^ (e - 1 - j) * (k - k_lo)) • P = ((ℓ : ℤ) ^ (e - 1) * d_j) • P := by
    rw [sub_zsmul, add_eq_zero_iff_eq_neg, neg_neg] at hzero
    exact hzero
  calc
    ((ℓ : ℤ) ^ (e - 1 - j)) • (Q - k_lo • P)
      = ((ℓ : ℤ) ^ (e - 1 - j)) • ((k - k_lo) • P) := by rw [hQ, sub_zsmul, sub_eq_add_neg]
    _ = ((ℓ : ℤ) ^ (e - 1 - j) * (k - k_lo)) • P := by rw [mul_zsmul]
    _ = ((ℓ : ℤ) ^ (e - 1) * d_j) • P := heq
    _ = (d_j * (ℓ : ℤ) ^ (e - 1)) • P := by rw [mul_comm]
    _ = d_j • (((ℓ : ℤ) ^ (e - 1)) • P) := by rw [mul_zsmul]

/-- Digit uniqueness in the order-`ℓ` bottom subgroup: if `addOrderOf P = ℓ^e` (`e ≥ 1`, `ℓ > 0`)
and `d₁ • (ℓ^(e - 1) • P) = d₂ • (ℓ^(e - 1) • P)` with `d₁, d₂ < ℓ`, then `d₁ = d₂`. -/
theorem ph_digit_unique {G : Type*} [AddCommGroup G]
    (P : G) (ℓ e : ℕ) (hℓ : 0 < ℓ) (he : 1 ≤ e) (hord : addOrderOf P = ℓ ^ e)
    (d₁ d₂ : ℕ) (hd₁ : d₁ < ℓ) (hd₂ : d₂ < ℓ)
    (heq : (d₁ : ℤ) • (((ℓ : ℤ) ^ (e - 1)) • P) = (d₂ : ℤ) • (((ℓ : ℤ) ^ (e - 1)) • P)) :
    d₁ = d₂ := by
  have hsub : (((d₁ : ℤ) - (d₂ : ℤ)) * (ℓ : ℤ) ^ (e - 1)) • P = 0 := by
    rw [mul_zsmul, sub_zsmul, heq, add_neg_cancel]
  have hdvd : ((ℓ ^ e : ℕ) : ℤ) ∣ (((d₁ : ℤ) - (d₂ : ℤ)) * (ℓ : ℤ) ^ (e - 1)) := by
    rw [← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
  have hpow : (ℓ : ℤ) ^ e = (ℓ : ℤ) * (ℓ : ℤ) ^ (e - 1) := by
    have hsplit : e = (e - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ, mul_comm]
  have hpos : (0 : ℤ) < (ℓ : ℤ) ^ (e - 1) := by positivity
  rw [Nat.cast_pow, hpow] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hdiff : (d₁ : ℤ) - (d₂ : ℤ) = (ℓ : ℤ) * q := by
    have hmul : ((d₁ : ℤ) - (d₂ : ℤ) - (ℓ : ℤ) * q) * (ℓ : ℤ) ^ (e - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h0 | hpow0
    · linarith
    · linarith
  have hq0 : q = 0 := by
    have hlt : -(ℓ : ℤ) < (ℓ : ℤ) * q := by omega
    have hgt : (ℓ : ℤ) * q < (ℓ : ℤ) := by omega
    have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ
    nlinarith
  subst hq0
  simp at hdiff
  omega

end PrimePowerLift

section BezoutCRT

/-- Bézout CRT recombination: given `u * m₁ + v * m₂ = 1`, the recombined value
`x = r₁ * v * m₂ + r₂ * u * m₁` satisfies `m₁ ∣ (x - r₁)` and `m₂ ∣ (x - r₂)`. -/
theorem ph_crt_recombine (m₁ m₂ u v r₁ r₂ : ℤ) (hbez : u * m₁ + v * m₂ = 1) :
    let x := r₁ * v * m₂ + r₂ * u * m₁
    m₁ ∣ (x - r₁) ∧ m₂ ∣ (x - r₂) := by
  dsimp only
  constructor
  · refine ⟨(r₂ - r₁) * u, ?_⟩
    linear_combination r₁ * hbez
  · refine ⟨(r₁ - r₂) * v, ?_⟩
    linear_combination r₂ * hbez

/-- CRT uniqueness modulo `m₁ * m₂` from a Bézout identity `u * m₁ + v * m₂ = 1`:
if `m₁ ∣ (x - y)` and `m₂ ∣ (x - y)`, then `(m₁ * m₂) ∣ (x - y)`. -/
theorem ph_crt_unique (m₁ m₂ u v x y : ℤ) (hbez : u * m₁ + v * m₂ = 1)
    (h1 : m₁ ∣ (x - y)) (h2 : m₂ ∣ (x - y)) :
    (m₁ * m₂) ∣ (x - y) := by
  rcases h1 with ⟨q₁, hq₁⟩
  rcases h2 with ⟨q₂, hq₂⟩
  refine ⟨q₂ * u + q₁ * v, ?_⟩
  linear_combination -(x - y) * hbez + v * m₂ * hq₁ + u * m₁ * hq₂

/-- Natural-number CRT uniqueness on `[0, m₁ * m₂)` for coprime moduli `m₁, m₂`. -/
theorem ph_crt_unique_nat (m₁ m₂ x y : ℕ) (hcop : Nat.Coprime m₁ m₂)
    (hx : x < m₁ * m₂) (hy : y < m₁ * m₂)
    (h1 : x % m₁ = y % m₁) (h2 : x % m₂ = y % m₂) :
    x = y := by
  have hm1 : x ≡ y [MOD m₁] := h1
  have hm2 : x ≡ y [MOD m₂] := h2
  have hprod : x ≡ y [MOD m₁ * m₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
  change x % (m₁ * m₂) = y % (m₁ * m₂) at hprod
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hprod
  exact hprod

/-- Existence of Bézout CRT recombination directly from `Nat.Coprime m₁ m₂`. -/
theorem ph_crt_recombine_of_coprime (m₁ m₂ : ℕ) (hcop : Nat.Coprime m₁ m₂) (r₁ r₂ : ℤ) :
    ∃ x : ℤ, (m₁ : ℤ) ∣ (x - r₁) ∧ (m₂ : ℤ) ∣ (x - r₂) := by
  have hbez : (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ = 1 := by
    have hg := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one] at hg
    simpa [Nat.cast_one] using hg.symm
  have hbez' : Nat.gcdA m₁ m₂ * (m₁ : ℤ) + Nat.gcdB m₁ m₂ * (m₂ : ℤ) = 1 := by
    linarith
  exact ⟨_, ph_crt_recombine m₁ m₂ (Nat.gcdA m₁ m₂) (Nat.gcdB m₁ m₂) r₁ r₂ hbez'⟩

end BezoutCRT

section ComplexityCollapse

/-- Cubic prime-power collapse: for every `ℓ ≥ 4`, `9 * ℓ < ℓ ^ 3`. -/
theorem ph_cubic_collapse (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    9 * ℓ < ℓ ^ 3 := by
  have hsq : 16 ≤ ℓ * ℓ := Nat.mul_le_mul hℓ hℓ
  have hpow : ℓ ^ 3 = ℓ * ℓ * ℓ := by ring
  rw [hpow]
  nlinarith

/-- General prime-power exponential collapse by induction on `e ≥ 3`:
for all `e ≥ 3` and `ℓ ≥ 4`, `e ^ 2 * ℓ < ℓ ^ e`. -/
theorem ph_general_collapse (e ℓ : ℕ) (he : 3 ≤ e) (hℓ : 4 ≤ ℓ) :
    e ^ 2 * ℓ < ℓ ^ e := by
  induction e, he using Nat.le_induction with
  | base =>
    simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using ph_cubic_collapse ℓ hℓ
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 3 * k ^ 2 := by nlinarith
    have hmul1 : (k + 1) ^ 2 * ℓ ≤ 3 * k ^ 2 * ℓ := Nat.mul_le_mul_right ℓ hstep
    have hmul2 : 3 * (k ^ 2 * ℓ) < ℓ * (k ^ 2 * ℓ) := by
      have hkpos : 0 < k ^ 2 * ℓ := by positivity
      nlinarith
    have hmul3 : ℓ * (k ^ 2 * ℓ) < ℓ * ℓ ^ k :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    have hpow : ℓ ^ (k + 1) = ℓ * ℓ ^ k := by rw [pow_succ, mul_comm]
    rw [hpow]
    linarith

/-- Real square-root complexity form: `e * √ℓ < √(ℓ^e)` for all `e ≥ 3` and `ℓ ≥ 4`,
confirming Pohlig-Hellman `O(e √ℓ)` prime-power lifting strictly beats naive
`O(√(ℓ^e))` BSGS/Pollard-rho. -/
theorem ph_general_collapse_sqrt (e ℓ : ℕ) (he : 3 ≤ e) (hℓ : 4 ≤ ℓ) :
    (e : ℝ) * Real.sqrt (ℓ : ℝ) < Real.sqrt ((ℓ : ℝ) ^ e) := by
  have hnat : (e : ℝ) ^ 2 * (ℓ : ℝ) < (ℓ : ℝ) ^ e := by
    exact_mod_cast ph_general_collapse e ℓ he hℓ
  have hℓ_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
  have hlhs_eq : ((e : ℝ) * Real.sqrt (ℓ : ℝ)) ^ 2 = (e : ℝ) ^ 2 * (ℓ : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hℓ_nonneg]
  have hrhs_eq : (Real.sqrt ((ℓ : ℝ) ^ e)) ^ 2 = (ℓ : ℝ) ^ e :=
    Real.sq_sqrt (by positivity)
  have hsq_lt : ((e : ℝ) * Real.sqrt (ℓ : ℝ)) ^ 2 < (Real.sqrt ((ℓ : ℝ) ^ e)) ^ 2 := by
    linarith
  have hlhs_nonneg : 0 ≤ (e : ℝ) * Real.sqrt (ℓ : ℝ) := by positivity
  have hrhs_nonneg : 0 ≤ Real.sqrt ((ℓ : ℝ) ^ e) := Real.sqrt_nonneg _
  nlinarith

/-- Bonus threshold for `ℓ = 3`: `e^2 * 3 < 3^e` for all `e ≥ 4`. -/
theorem ph_collapse_base3 (e : ℕ) (he : 4 ≤ e) :
    e ^ 2 * 3 < 3 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 < 3 * k ^ 2 := by nlinarith
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ, mul_comm]
    rw [hpow]
    nlinarith

/-- Bonus threshold for `ℓ = 2`: `e^2 * 2 < 2^e` for all `e ≥ 8`. -/
theorem ph_collapse_base2 (e : ℕ) (he : 8 ≤ e) :
    e ^ 2 * 2 < 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 < 2 * k ^ 2 := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    rw [hpow]
    nlinarith

end ComplexityCollapse

end ECDLP.R989
