import Mathlib

/-!
# T-8012: Division-Free Modular Reduction Correctness & Conditional-Subtraction Bounds
# (Montgomery `REDC`, Barrett Reduction, secp256k1 Pseudo-Mersenne, NIST P-256 Solinas)

Formalizes all three division-free reduction algorithms and their exact
conditional-subtraction bounds:
1. `montgomery_redc_divisible`, `montgomery_redc_congruence`,
   `montgomery_redc_lt_two_p`: For `p * N' + 1 ≡ 0 (mod R)` and `T < p * R`,
   `m = (T * N') % R` yields `R ∣ (T + m * p)`, `((T + m * p) / R) * R ≡ T (mod p)`,
   and `(T + m * p) / R < 2 * p` (at most 1 conditional subtraction).
2. `barrett_no_underflow`, `barrett_upper_bound_4p`, `barrett_upper_bound_3p`:
   For `B > 0, p > 0`, `μ = B^2 / p`, `T < p^2`, `q3 = ((T / B) * μ) / B`,
   proves `q3 * p ≤ T` (zero underflow), `T - q3 * p < 4 * p` whenever `p ≤ B < 2 * p`,
   and `T - q3 * p < 3 * p` whenever `p ≤ B` and `B^2 ≤ p * B + p^2` (covering
   secp256k1, NIST P-256, and `p_rand`).
3. `secp256k1_fold_congruence` & `secp256k1_two_fold_lt_two_p`: Exact two-fold
   pseudo-Mersenne reduction for `p = 2^256 - c` (`c = 2^32 + 977`) yields
   `V ≡ T (mod p)` and `V < 2 * p` (at most 1 conditional subtraction).
4. `p256_solinas_16word_congruence`: Exact FIPS 186-4 16-word (32-bit) Solinas
   linear combination `s1 + 2*s2 + 2*s3 + s4 + s5 - s6 - s7 - s8 - s9` equals
   `∑_{i=0}^{15} c_i * 2^(32*i)` modulo `p_P256 = 2^256 - 2^224 + 2^192 + 2^96 - 1`.
-/

namespace ModularReductionBounds

section MontgomeryREDC

/-- Montgomery `REDC` divisibility: if `R ∣ (p * N' + 1)` and `m = (T * N') % R`,
then `R ∣ (T + m * p)`. -/
theorem montgomery_redc_divisible (p R N' T : ℕ)
    (hinv : R ∣ p * N' + 1) :
    let m := (T * N') % R
    R ∣ T + m * p := by
  dsimp only
  rcases hinv with ⟨k, hk⟩
  have hmod : (T * N') % R * p + R * ((T * N') / R) * p = T * N' * p := by
    have hdm := Nat.div_add_mod (T * N') R
    calc
      (T * N') % R * p + R * ((T * N') / R) * p
          = (R * ((T * N') / R) + (T * N') % R) * p := by ring
      _ = (T * N') * p := by rw [hdm]
  have hsum : T + (T * N') % R * p + R * ((T * N') / R) * p = R * (T * k) := by
    calc
      T + (T * N') % R * p + R * ((T * N') / R) * p
          = T + ((T * N') % R * p + R * ((T * N') / R) * p) := by ring
      _ = T + T * N' * p := by rw [hmod]
      _ = T * (p * N' + 1) := by ring
      _ = T * (R * k) := by rw [hk]
      _ = R * (T * k) := by ring
  have hdiv_all : R ∣ T + (T * N') % R * p + R * (((T * N') / R) * p) := by
    refine ⟨T * k, ?_⟩
    simpa [mul_assoc] using hsum
  have hdiv_rhs : R ∣ R * (((T * N') / R) * p) := dvd_mul_right R _
  exact (Nat.dvd_add_left hdiv_rhs).mp hdiv_all

/-- Montgomery `REDC` modular congruence: `((T + m * p) / R) * R ≡ T [MOD p]`. -/
theorem montgomery_redc_congruence (p R N' T : ℕ)
    (hinv : R ∣ p * N' + 1) :
    let m := (T * N') % R
    ((T + m * p) / R) * R ≡ T [MOD p] := by
  dsimp only
  have hdiv : R ∣ T + (T * N') % R * p := montgomery_redc_divisible p R N' T hinv
  have hmul : ((T + (T * N') % R * p) / R) * R = T + (T * N') % R * p :=
    Nat.div_mul_cancel hdiv
  rw [hmul, Nat.ModEq]
  simp [Nat.add_mul_mod_self_right]

/-- Montgomery `REDC` tight upper bound: if `T < p * R`, then
`(T + m * p) / R < 2 * p` (requiring at most 1 conditional subtraction). -/
theorem montgomery_redc_lt_two_p (p R N' T : ℕ) (hR : 0 < R) (hT : T < p * R) :
    let m := (T * N') % R
    (T + m * p) / R < 2 * p := by
  dsimp only
  have hm : (T * N') % R < R := Nat.mod_lt _ hR
  have hmp : (T * N') % R * p ≤ (R - 1) * p := Nat.mul_le_mul_right p (Nat.le_sub_one_of_lt hm)
  have hlt : T + (T * N') % R * p < (2 * p) * R := by
    have h1 : (R - 1) * p + p = R * p := by
      have : R - 1 + 1 = R := Nat.sub_add_cancel hR
      calc (R - 1) * p + p = (R - 1 + 1) * p := by ring
        _ = R * p := by rw [this]
    nlinarith [hT, hmp, h1]
  exact (Nat.div_lt_iff_lt_mul hR).mpr hlt

end MontgomeryREDC

section BarrettReduction

/-- Barrett quotient never overestimates: `q3 * p ≤ T` where `μ = B^2 / p` and
`q3 = ((T / B) * μ) / B`. -/
theorem barrett_no_underflow (p B T : ℕ) (hB : 0 < B) :
    let μ := B ^ 2 / p
    let q3 := ((T / B) * μ) / B
    q3 * p ≤ T := by
  dsimp only
  have h1 : (B ^ 2 / p) * p ≤ B ^ 2 := Nat.div_mul_le_self (B ^ 2) p
  have h2 : ((T / B) * (B ^ 2 / p) / B) * B ≤ (T / B) * (B ^ 2 / p) :=
    Nat.div_mul_le_self _ B
  have h3 : (T / B) * B ≤ T := Nat.div_mul_le_self T B
  have hB2 : 0 < B ^ 2 := pow_pos hB 2
  have hstep : ((T / B) * (B ^ 2 / p) / B) * p * B ^ 2 ≤ T * B ^ 2 := by
    calc
      ((T / B) * (B ^ 2 / p) / B) * p * B ^ 2
          = (((T / B) * (B ^ 2 / p) / B) * B) * p * B := by ring
      _ ≤ ((T / B) * (B ^ 2 / p)) * p * B := by gcongr
      _ = (T / B) * ((B ^ 2 / p) * p) * B := by ring
      _ ≤ (T / B) * B ^ 2 * B := by gcongr
      _ = ((T / B) * B) * B ^ 2 := by ring
      _ ≤ T * B ^ 2 := by gcongr
  exact Nat.le_of_mul_le_mul_right hstep hB2

/-- Barrett upper bound for general 256-bit primes `p ≤ B < 2 * p`:
when `T < p^2`, `T - q3 * p < 4 * p` (at most 3 conditional subtractions). -/
theorem barrett_upper_bound_4p (p B T : ℕ) (hp : 0 < p) (hB : 0 < B)
    (hpB : p ≤ B) (hB2p : B < 2 * p) (hT : T < p ^ 2) :
    let μ := B ^ 2 / p
    let q3 := ((T / B) * μ) / B
    T - q3 * p < 4 * p := by
  dsimp only
  have hmu : B ^ 2 < (B ^ 2 / p + 1) * p := by
    have hdm := Nat.div_add_mod (B ^ 2) p
    have hmod := Nat.mod_lt (B ^ 2) hp
    nlinarith
  have hq3 : (T / B) * (B ^ 2 / p) < ((T / B) * (B ^ 2 / p) / B + 1) * B := by
    have hdm := Nat.div_add_mod ((T / B) * (B ^ 2 / p)) B
    have hmod := Nat.mod_lt ((T / B) * (B ^ 2 / p)) hB
    nlinarith
  have hTB : T < (T / B + 1) * B := by
    have hdm := Nat.div_add_mod T B
    have hmod := Nat.mod_lt T hB
    nlinarith
  have hTB_lt_p : T / B < p := by
    have hTpB : T < p * B := by nlinarith [hT, hpB]
    exact (Nat.div_lt_iff_lt_mul hB).mpr hTpB
  have hmul : T * B < (((T / B) * (B ^ 2 / p) / B) * p + 4 * p) * B := by
    have h1 : (T / B) * B ^ 2 ≤ (T / B) * (B ^ 2 / p) * p + (T / B) * p := by
      have := Nat.mul_le_mul_left (T / B) (le_of_lt hmu)
      linarith
    have h2 : (T / B) * (B ^ 2 / p) * p < ((T / B) * (B ^ 2 / p) / B) * B * p + B * p := by
      nlinarith [hq3]
    have h3 : T * B < (T / B) * B ^ 2 + B ^ 2 := by nlinarith [hTB]
    have h4 : (T / B) * p + B * p + B ^ 2 < 4 * p * B := by
      nlinarith [hTB_lt_p, hpB, hB2p]
    nlinarith [h1, h2, h3, h4]
  have hlt : T < ((T / B) * (B ^ 2 / p) / B) * p + 4 * p :=
    Nat.lt_of_mul_lt_mul_right hmul
  omega

/-- Tighter Barrett upper bound for primes with `p ≤ B` and `B^2 ≤ p * B + p^2`
(i.e. `B / p ≤ (1 + √5)/2 ≈ 1.618`, covering secp256k1, NIST P-256, and `p_rand`):
when `T < p^2`, `T - q3 * p < 3 * p` (at most 2 conditional subtractions). -/
theorem barrett_upper_bound_3p (p B T : ℕ) (hp : 0 < p) (hB : 0 < B)
    (hpB : p ≤ B) (hgold : B ^ 2 ≤ p * B + p ^ 2) (hT : T < p ^ 2) :
    let μ := B ^ 2 / p
    let q3 := ((T / B) * μ) / B
    T - q3 * p < 3 * p := by
  dsimp only
  have hmu : B ^ 2 < (B ^ 2 / p + 1) * p := by
    have hdm := Nat.div_add_mod (B ^ 2) p
    have hmod := Nat.mod_lt (B ^ 2) hp
    nlinarith
  have hq3 : (T / B) * (B ^ 2 / p) < ((T / B) * (B ^ 2 / p) / B + 1) * B := by
    have hdm := Nat.div_add_mod ((T / B) * (B ^ 2 / p)) B
    have hmod := Nat.mod_lt ((T / B) * (B ^ 2 / p)) hB
    nlinarith
  have hTB : T < (T / B + 1) * B := by
    have hdm := Nat.div_add_mod T B
    have hmod := Nat.mod_lt T hB
    nlinarith
  have hTB_mul : (T / B) * B < p ^ 2 := by
    have := Nat.div_mul_le_self T B
    omega
  have hcube : p ^ 3 + B ^ 3 ≤ 2 * p * B ^ 2 := by
    -- (B - p) * (p * B + p^2 - B^2) >= 0 implies p^3 + B^3 <= 2 * p * B^2
    have h1 : B * B ^ 2 ≤ B * (p * B + p ^ 2) := Nat.mul_le_mul_left B hgold
    have h2 : p * (p * B + p ^ 2) ≥ p * B ^ 2 := Nat.mul_le_mul_left p hgold
    nlinarith [h1, h2, hpB]
  have hmul : T * B ^ 2 < (((T / B) * (B ^ 2 / p) / B) * p + 3 * p) * B ^ 2 := by
    have h1 : (T / B) * B ^ 2 ≤ (T / B) * (B ^ 2 / p) * p + (T / B) * p := by
      have := Nat.mul_le_mul_left (T / B) (le_of_lt hmu)
      linarith
    have h2 : (T / B) * (B ^ 2 / p) * p < ((T / B) * (B ^ 2 / p) / B) * B * p + B * p := by
      nlinarith [hq3]
    have h3 : T * B < (T / B) * B ^ 2 + B ^ 2 := by nlinarith [hTB]
    have h4 : (T / B) * p * B + B * p * B + B ^ 2 * B < 3 * p * B ^ 2 := by
      have hTBp : (T / B) * p * B < p ^ 3 := by nlinarith [hTB_mul, hp]
      nlinarith [hTBp, hcube]
    nlinarith [h1, h2, h3, h4]
  have hlt : T < ((T / B) * (B ^ 2 / p) / B) * p + 3 * p :=
    Nat.lt_of_mul_lt_mul_right hmul
  omega

end BarrettReduction

section Secp256k1PseudoMersenne

/-- Pseudo-Mersenne folding congruence for `p = 2^256 - c`:
`(T % 2^256) + (T / 2^256) * c ≡ T [MOD p]`. -/
theorem secp256k1_fold_congruence (T : ℕ) :
    let c : ℕ := 2 ^ 32 + 977
    let p : ℕ := 2 ^ 256 - c
    T % 2 ^ 256 + (T / 2 ^ 256) * c ≡ T [MOD p] := by
  dsimp only
  have hp_add : 2 ^ 256 = (2 ^ 256 - (2 ^ 32 + 977)) + (2 ^ 32 + 977) := by norm_num
  have hdm : 2 ^ 256 * (T / 2 ^ 256) + T % 2 ^ 256 = T := Nat.div_add_mod T (2 ^ 256)
  rw [Nat.ModEq]
  have hrew : T = (T % 2 ^ 256 + (T / 2 ^ 256) * (2 ^ 32 + 977)) +
      (T / 2 ^ 256) * (2 ^ 256 - (2 ^ 32 + 977)) := by
    calc
      T = 2 ^ 256 * (T / 2 ^ 256) + T % 2 ^ 256 := hdm.symm
      _ = ((2 ^ 256 - (2 ^ 32 + 977)) + (2 ^ 32 + 977)) * (T / 2 ^ 256) + T % 2 ^ 256 := by
          rw [← hp_add]
      _ = (T % 2 ^ 256 + (T / 2 ^ 256) * (2 ^ 32 + 977)) +
          (T / 2 ^ 256) * (2 ^ 256 - (2 ^ 32 + 977)) := by ring
  conv_rhs => rw [hrew]
  rw [Nat.add_mul_mod_self_right]

/-- Two-fold pseudo-Mersenne reduction on secp256k1 lands strictly below `2 * p`,
requiring at most 1 conditional subtraction. -/
theorem secp256k1_two_fold_lt_two_p (T : ℕ) (hT : T < (2 ^ 256) ^ 2) :
    let c : ℕ := 2 ^ 32 + 977
    let p : ℕ := 2 ^ 256 - c
    let U := T % 2 ^ 256 + (T / 2 ^ 256) * c
    let V := U % 2 ^ 256 + (U / 2 ^ 256) * c
    V < 2 * p := by
  dsimp only
  have hThi : T / 2 ^ 256 < 2 ^ 256 := by
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [sq] using hT)
  have hTlo : T % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt T (by positivity)
  have hU_lt : T % 2 ^ 256 + (T / 2 ^ 256) * (2 ^ 32 + 977) < (2 ^ 33) * (2 ^ 256) := by
    have hc : 2 ^ 32 + 977 + 1 ≤ 2 ^ 33 := by norm_num
    nlinarith [hThi, hTlo, hc]
  have hUhi : (T % 2 ^ 256 + (T / 2 ^ 256) * (2 ^ 32 + 977)) / 2 ^ 256 < 2 ^ 33 := by
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hU_lt
  have hUlo : (T % 2 ^ 256 + (T / 2 ^ 256) * (2 ^ 32 + 977)) % 2 ^ 256 < 2 ^ 256 :=
    Nat.mod_lt _ (by positivity)
  have hbound : 2 ^ 256 + 2 ^ 33 * (2 ^ 32 + 977) ≤ 2 * (2 ^ 256 - (2 ^ 32 + 977)) := by
    norm_num
  nlinarith [hUhi, hUlo, hbound]

end Secp256k1PseudoMersenne

section P256Solinas

/-- **Exact FIPS 186-4 NIST P-256 Solinas 16-word folding congruence**:
for any 16 words `c₀..c₁₅ : ℤ` (32-bit limbs of a 512-bit product), the
multiplication-free Solinas linear combination
`s1 + 2*s2 + 2*s3 + s4 + s5 - s6 - s7 - s8 - s9` is congruent modulo
`p_P256 = 2^256 - 2^224 + 2^192 + 2^96 - 1` to `∑_{i=0}^{15} c_i * 2^(32*i)`. -/
theorem p256_solinas_16word_congruence
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ℤ) :
    let W : ℤ := 2 ^ 32
    let p : ℤ := W ^ 8 - W ^ 7 + W ^ 6 + W ^ 3 - 1
    let T : ℤ :=
      c0 + c1 * W + c2 * W ^ 2 + c3 * W ^ 3 + c4 * W ^ 4 + c5 * W ^ 5 + c6 * W ^ 6 + c7 * W ^ 7 +
      c8 * W ^ 8 + c9 * W ^ 9 + c10 * W ^ 10 + c11 * W ^ 11 + c12 * W ^ 12 + c13 * W ^ 13 +
      c14 * W ^ 14 + c15 * W ^ 15
    let s1 : ℤ := c0 + c1 * W + c2 * W ^ 2 + c3 * W ^ 3 + c4 * W ^ 4 + c5 * W ^ 5 + c6 * W ^ 6 + c7 * W ^ 7
    let s2 : ℤ := c11 * W ^ 3 + c12 * W ^ 4 + c13 * W ^ 5 + c14 * W ^ 6 + c15 * W ^ 7
    let s3 : ℤ := c12 * W ^ 3 + c13 * W ^ 4 + c14 * W ^ 5 + c15 * W ^ 6
    let s4 : ℤ := c8 + c9 * W + c10 * W ^ 2 + c14 * W ^ 6 + c15 * W ^ 7
    let s5 : ℤ := c9 + c10 * W + c11 * W ^ 2 + c13 * W ^ 3 + c14 * W ^ 4 + c15 * W ^ 5 + c13 * W ^ 6 + c8 * W ^ 7
    let s6 : ℤ := c11 + c12 * W + c13 * W ^ 2 + c8 * W ^ 6 + c10 * W ^ 7
    let s7 : ℤ := c12 + c13 * W + c14 * W ^ 2 + c15 * W ^ 3 + c9 * W ^ 6 + c11 * W ^ 7
    let s8 : ℤ := c13 + c14 * W + c15 * W ^ 2 + c8 * W ^ 3 + c9 * W ^ 4 + c10 * W ^ 5 + c12 * W ^ 7
    let s9 : ℤ := c14 + c15 * W + c9 * W ^ 3 + c10 * W ^ 4 + c11 * W ^ 5 + c13 * W ^ 7
    p ∣ (T - (s1 + 2 * s2 + 2 * s3 + s4 + s5 - s6 - s7 - s8 - s9)) := by
  dsimp only
  refine ⟨c8 * 1 +
          c9 * 4294967297 +
          c10 * 18446744078004518912 +
          c11 * 79228162532711081667253501951 +
          c12 * 340282367000166625977638945021017194495 +
          c13 * 1461501637671185285124623296161210883009696235519 +
          c14 * 6277101736848182401166692341332123086285927382448418586623 +
          c15 * 26959946673427741530053695850515137729844644212646842236464328081408, ?_⟩
  ring

end P256Solinas

end ModularReductionBounds
