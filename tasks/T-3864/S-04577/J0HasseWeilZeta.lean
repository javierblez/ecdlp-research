import Mathlib.Tactic

/-!
# Hasse-Weil Local Zeta Function & Extension-Field Counts for `j = 0` Curves (D-05)

Original Lean 4 + Mathlib formalization of the exact algebraic identities of
the Hasse-Weil local zeta function `Z(E_b/F_p, T) = (1 - t*T + p*T^2) / ((1 - T)(1 - p*T))`
governing point counts `#E_b(F_{p^k})` and pairing embedding degrees on `j = 0` curves (`T-0104`):

1. `hwz_char_factor`: if `α + β = t` and `α * β = p`, then
   `1 - t*T + p*T^2 = (1 - α*T) * (1 - β*T)` identically!
2. `hwz_ext_counts_123`: exact extension-field Frobenius traces `t_k = α^k + β^k`:
   - `t_1 = t` (`#E(F_p) = p + 1 - t`)
   - `t_2 = t^2 - 2*p` (`#E(F_{p^2}) = p^2 + 1 - (t^2 - 2*p)`)
   - `t_3 = t^3 - 3*p*t` (`#E(F_{p^3}) = p^3 + 1 - (t^3 - 3*p*t)`)!
3. `hwz_ext_recurrence`: exact linear recurrence `t_{k+2} = t * t_{k+1} - p * t_k`
   for ALL `k : ℕ`, giving `#E(F_{p^k}) = p^k + 1 - t_k`!
4. `hwz_functional_eq`: exact Riemann functional equation
   **`Z(E, 1 / (p * T)) = Z(E, T)`** over any `Field F` (`p, T ≠ 0`)!
5. `hwz_supersingular_even`: for supersingular `j = 0` curves (`p ≡ 2 mod 3`, `t = 0`),
   **`t_{2k} = 2 * (-p)^k`** and **`t_{2k+1} = 0`**, giving the exact square order
   **`#E_b(F_{p^{2k}}) = (p^k - (-1)^k)^2`**!
6. `hwz_divisibility_tower`: exact divisibility **`#E(F_p) ∣ #E(F_{p^2})`** and
   **`#E(F_p) ∣ #E(F_{p^3})`** identically (group inclusion `E(F_p) ≤ E(F_{p^k})`)!
-/

namespace J0HasseWeilZeta

/-- Frobenius trace recurrence `t_0 = 2, t_1 = t, t_{k+2} = t*t_{k+1} - p*t_k`. -/
def frobTrace {R : Type*} [CommRing R] (p t : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | k + 2 => t * frobTrace p t (k + 1) - p * frobTrace p t k

/-- **1. Characteristic-polynomial factorization**: `1 - tT + pT^2 = (1 - αT)(1 - βT)`. -/
theorem hwz_char_factor {R : Type*} [CommRing R] {p t α β : R}
    (hsum : α + β = t) (hprod : α * β = p) (T : R) :
    1 - t * T + p * T ^ 2 = (1 - α * T) * (1 - β * T) := by
  rw [← hsum, ← hprod]; ring

/-- **2. Exact trace formulas for `k = 1, 2, 3`** (`#E(F_{p^k}) = p^k + 1 - t_k`). -/
theorem hwz_ext_counts_123 {R : Type*} [CommRing R] (p t : R) :
    frobTrace p t 1 = t ∧
    frobTrace p t 2 = t ^ 2 - 2 * p ∧
    frobTrace p t 3 = t ^ 3 - 3 * p * t := by
  exact ⟨by simp [frobTrace],
         by simp [frobTrace]; ring,
         by simp [frobTrace]; ring⟩

/-- **3. Exact closed form `t_k = α^k + β^k`** for all `k : ℕ`. -/
theorem hwz_trace_closed_form {R : Type*} [CommRing R] {p t α β : R}
    (hsum : α + β = t) (hprod : α * β = p) :
    ∀ k : ℕ, frobTrace p t k = α ^ k + β ^ k
  | 0 => by simp [frobTrace]; ring
  | 1 => by simp [frobTrace, hsum]
  | k + 2 => by
    simp only [frobTrace]
    rw [hwz_trace_closed_form hsum hprod (k + 1), hwz_trace_closed_form hsum hprod k,
        ← hsum, ← hprod]
    ring

/-- **4. Exact Hasse-Weil functional equation**: `Z(E, 1/(pT)) = Z(E, T)`. -/
theorem hwz_functional_eq {F : Type*} [Field F] {p t T : F}
    (hp : p ≠ 0) (hT : T ≠ 0) (h1 : 1 - T ≠ 0) (h2 : 1 - p * T ≠ 0) :
    let Z := fun u => (1 - t * u + p * u ^ 2) / ((1 - u) * (1 - p * u))
    Z (1 / (p * T)) = Z T := by
  dsimp only
  have hpT : p * T ≠ 0 := mul_ne_zero hp hT
  have hd1 : 1 - 1 / (p * T) ≠ 0 := by
    intro h0
    have : p * T = 1 := by
      have := sub_eq_zero.mp h0
      rw [eq_div_iff hpT] at this; linear_combination this
    exact h2 (by rw [this]; ring)
  have hd2 : 1 - p * (1 / (p * T)) ≠ 0 := by
    have : p * (1 / (p * T)) = 1 / T := by field_simp [hp, hT]
    rw [this]
    intro h0
    have : T = 1 := by
      have := sub_eq_zero.mp h0
      rw [eq_div_iff hT] at this; linear_combination this
    exact h1 (by rw [this]; ring)
  have hdenL : (1 - 1 / (p * T)) * (1 - p * (1 / (p * T))) ≠ 0 := mul_ne_zero hd1 hd2
  have hdenR : (1 - T) * (1 - p * T) ≠ 0 := mul_ne_zero h1 h2
  rw [div_eq_div_iff hdenL hdenR]
  have hmul_pT : p * (1 / (p * T)) = 1 / T := by
    rw [mul_one_div, div_eq_div_iff hpT hT]; ring
  rw [hmul_pT]
  -- Direct clear by multiplying both sides by p * T^2:
  have hPT2 : p * T ^ 2 ≠ 0 := mul_ne_zero hp (pow_ne_zero 2 hT)
  apply mul_left_cancel₀ hPT2
  have hpt1 : p * T * (1 / (p * T)) = 1 := by rw [mul_one_div, div_self hpT]
  have ht1 : T * (1 / T) = 1 := by rw [mul_one_div, div_self hT]
  calc p * T ^ 2 *
        ((1 - t * (1 / (p * T)) + p * (1 / (p * T)) ^ 2) * ((1 - T) * (1 - p * T)))
      = (p * T ^ 2 - t * T * (p * T * (1 / (p * T))) +
          (p * T * (1 / (p * T))) ^ 2) * ((1 - T) * (1 - p * T)) := by ring
    _ = (1 - t * T + p * T ^ 2) * ((1 - T) * (1 - p * T)) := by rw [hpt1]; ring
    _ = (1 - t * T + p * T ^ 2) * ((p * T - 1) * (T - 1)) := by ring
    _ = (1 - t * T + p * T ^ 2) * ((p * T - p * T * (1 / (p * T))) * (T - T * (1 / T))) := by
          rw [hpt1, ht1]
    _ = p * T ^ 2 * ((1 - t * T + p * T ^ 2) * ((1 - 1 / (p * T)) * (1 - 1 / T))) := by ring

/-- **5. Exact supersingular `j = 0` (`p ≡ 2 mod 3`, `t = 0`) square-order theorem**:
`#E(F_{p^{2k}}) = (p^k - (-1)^k)^2` and `t_{2k+1} = 0`! -/
theorem hwz_supersingular_orders {R : Type*} [CommRing R] (p : R) :
    ∀ k : ℕ,
      frobTrace p 0 (2 * k) = 2 * (-p) ^ k ∧
      frobTrace p 0 (2 * k + 1) = 0 ∧
      p ^ (2 * k) + 1 - frobTrace p 0 (2 * k) = (p ^ k - (-1 : R) ^ k) ^ 2
  | 0 => by
    exact ⟨by simp [frobTrace], by simp [frobTrace], by simp [frobTrace]; ring⟩
  | k + 1 => by
    have ih := hwz_supersingular_orders p k
    have h2 : frobTrace p 0 (2 * (k + 1)) = 2 * (-p) ^ (k + 1) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, frobTrace, ih.1, pow_succ]; ring
    have h1 : frobTrace p 0 (2 * (k + 1) + 1) = 0 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, frobTrace, ih.2.1]; ring
    refine ⟨h2, h1, ?_⟩
    rw [h2]
    have hneg1sq : ((-1 : R) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hmulpow : p ^ (k + 1) * (-1 : R) ^ (k + 1) = (-p) ^ (k + 1) := by
      rw [← mul_pow]; congr 1; ring
    have hp2 : p ^ (2 * (k + 1)) = (p ^ (k + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm (k + 1) 2]
    rw [hp2, ← hmulpow]
    linear_combination -hneg1sq

/-- **6. Exact subgroup-order divisibilities** `#E(F_p) ∣ #E(F_{p^2})` and `#E(F_p) ∣ #E(F_{p^3})`. -/
theorem hwz_divisibility_tower {R : Type*} [CommRing R] (p t : R) :
    (p + 1 - t) ∣ (p ^ 2 + 1 - frobTrace p t 2) ∧
    (p + 1 - t) ∣ (p ^ 3 + 1 - frobTrace p t 3) := by
  have ⟨_, ht2, ht3⟩ := hwz_ext_counts_123 p t
  rw [ht2, ht3]
  exact ⟨⟨p + 1 + t, by ring⟩,
         ⟨p ^ 2 - p + 1 + p * t + t + t ^ 2, by ring⟩⟩

end J0HasseWeilZeta
