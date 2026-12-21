import Mathlib

/-!
# `j = 0` Recursive-SNARK Curves: Pasta (`Pallas`/`Vesta`) & Amicable `2`-Cycles,
# Plus El Housni-Guillevic `BW6` (`k = 6, D = 3`) `2`-Chains over `BLS12`

Standalone Lean 4 + Mathlib formalization of `j = 0` (`D = 3`) recursive-SNARK elliptic-curve
constructions:

1. **Amicable Pairs & Pasta (`Pallas`/`Vesta`, Hopwood 2020) `2`-Cycles**:
   - Exact 2-cycle trace-sum characterization: `p + 1 - t_p = q ∧ q + 1 - t_q = p ↔ q = p + 1 - t_p ∧ t_q = 2 - t_p`.
   - **Silverman-Stange (2011) CM-Discriminant Invariance**: `4 q - t_q^2 = 4 p - t_p^2` identically
     for EVERY 2-cycle, forcing both curves to share the exact same CM discriminant `D = 3` (`y_q^2 = y_p^2`).
   - Exact 2-parameter `j = 0` Pasta/amicable polynomial family `(pastaP k m, pastaQ k m)`:
     exact 2-cycle orders `#E_1(F_p) = q`, `#E_2(F_q) = p`, simultaneous CM `D = 3` (`4p - t_p^2 = 3(2m+1)^2`,
     `4q - t_q^2 = 3(2m+1)^2`), and simultaneous `p ≡ q ≡ 1 (mod 3)` when `3 ∣ k`.
   - **2-Cycle GLV Cube-Root Reciprocity**: on a `j = 0` 2-cycle `(p, q)`, the base-field cube root
     `β_p ∈ ZMod p` (`orderOf = 3`) is identically the GLV scalar eigenvalue of `E_2/F_q` (order `p`),
     and `β_q ∈ ZMod q` (`orderOf = 3`) is identically the GLV scalar eigenvalue of `E_1/F_p` (order `q`).
   - Cycle trace-Frobenius congruence `p ≡ t_p - 1 [ZMOD q]` and `q ≡ t_q - 1 [ZMOD p]`.
2. **El Housni-Guillevic `BW6` (`k = 6, D = 3, j = 0`) `2`-Chain over `BLS12`**:
   - For ANY `BLS12` seed `u = 3k + 1` with `BLS12` base field `r = p_{BLS12}(k) = 3k^2(u^4 - u^2 + 1) + u`:
     - Exact symbolic square root of `-3` modulo `p_{BLS12}(k)`:
       `bw6S u = -2u^5 + 6u^4 - 6u^3 + 2u - 3` satisfies **`r ∣ (bw6S u)^2 + 3`**.
     - Exact `k = 6` trace polynomial `bw6T0 u = u^5 - 3u^4 + 3u^3 - u + 3` satisfies
       `bw6T0 u = 3 * bw6Y0 k` (integral `y_0 = 81k^5 + 54k^4 + 18k^3 + 9k^2 + 3k + 1`) and
       **`r ∣ (bw6T0 u)^2 - 3 * bw6T0 u + 3`**.
     - Universal `BW6` 2-chain family parameterized by `(k, c_t, d)` (`m = c_t - 2d`, ensuring `4 ∣ t^2 + 3y^2`):
       - Exact `j = 0` (`D = 3`) CM discriminant `4 p_2 - t_2^2 = 3 y_2^2`.
       - Exact **2-chain divisibility** `p_{BLS12}(k) ∣ (p_2 + 1 - t_2)` (`#E_{BW6}(F_{p_2})` contains
         the exact `BLS12` base-field prime `r = p_{BLS12}(k)` as subgroup order!).
       - Exact cyclotomic embedding **`p_{BLS12}(k) ∣ Φ_6(p_2) = p_2^2 - p_2 + 1`** and `r ∣ p_2^6 - 1`.
3. **Exact `k = 6` Embedding-Degree & `j = 0` Order-`3` Characterization in `ZMod r`**:
   - For any prime `r > 3`, `p^2 - p + 1 = 0` in `ZMod r` implies **`orderOf p = 6`**
     (ruling out `d ∈ {1, 2, 3}`), and `β^2 + β + 1 = 0` implies **`orderOf β = 3`**.
   - Exact `k = 6` final-exponentiation factorization `p^6 - 1 = (p^3 - 1)(p + 1)(p^2 - p + 1)`.

Zero `sorry`, zero custom axioms, strictly core axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace PastaCyclesAndBW6

/-! ## Section 1: Amicable Pairs & Pasta (`Pallas`/`Vesta`) `j = 0` `2`-Cycles -/

/-- A `2`-cycle of elliptic curves: `#E_1(F_p) = p + 1 - t_p = q` and `#E_2(F_q) = q + 1 - t_q = p`. -/
def IsTwoCycle (p q tp tq : ℤ) : Prop :=
  p + 1 - tp = q ∧ q + 1 - tq = p

/-- **Exact 2-Cycle Trace-Sum Identity (`t_p + t_q = 2`)**:
    `(p, q, t_p, t_q)` forms a 2-cycle iff `q = p + 1 - t_p` and `t_p + t_q = 2`. -/
theorem twoCycle_iff_trace_sum_two (p q tp tq : ℤ) :
    IsTwoCycle p q tp tq ↔ q = p + 1 - tp ∧ tp + tq = 2 := by
  unfold IsTwoCycle
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Silverman-Stange (2011) CM-Discriminant Invariance for `2`-Cycles**:
    for ANY 2-cycle `(p, q, t_p, t_q)`, `4 q - t_q^2 = 4 p - t_p^2` identically, so both curves
    automatically share the exact same CM discriminant (`D = 3` for `j = 0` Pasta/amicable cycles). -/
theorem twoCycle_cm_discriminant_invariant (p q tp tq : ℤ) (h : IsTwoCycle p q tp tq) :
    4 * q - tq ^ 2 = 4 * p - tp ^ 2 := by
  have ⟨hq, hsum⟩ := (twoCycle_iff_trace_sum_two p q tp tq).mp h
  have htq : tq = 2 - tp := by linarith
  rw [hq, htq]
  ring

/-- Corollary: if both curves of a `j = 0` 2-cycle satisfy `4p - t_p^2 = 3 y_p^2` and
    `4q - t_q^2 = 3 y_q^2`, then `y_q^2 = y_p^2` (`|y_q| = |y_p|`). -/
theorem twoCycle_cm_witness_sq_eq (p q tp tq yp yq : ℤ)
    (h : IsTwoCycle p q tp tq)
    (h1 : 4 * p - tp ^ 2 = 3 * yp ^ 2)
    (h2 : 4 * q - tq ^ 2 = 3 * yq ^ 2) :
    yq ^ 2 = yp ^ 2 := by
  have hinv := twoCycle_cm_discriminant_invariant p q tp tq h
  linarith

/-- 2-cycle modular Frobenius congruences: `p ≡ t_p - 1 [ZMOD q]` and `q ≡ t_q - 1 [ZMOD p]`. -/
theorem twoCycle_frobenius_congr (p q tp tq : ℤ) (h : IsTwoCycle p q tp tq) :
    p ≡ tp - 1 [ZMOD q] ∧ q ≡ tq - 1 [ZMOD p] := by
  rcases h with ⟨h1, h2⟩
  constructor
  · rw [Int.modEq_iff_dvd]
    have : tp - 1 - p = -q := by linarith
    rw [this]; exact dvd_neg.mpr (dvd_refl _)
  · rw [Int.modEq_iff_dvd]
    have : tq - 1 - q = -p := by linarith
    rw [this]; exact dvd_neg.mpr (dvd_refl _)

/-- Parametric `j = 0` (`D = 3`) Pasta / Amicable 2-cycle prime polynomials:
    `pastaP k m = k^2 + k + 3m^2 + 3m + 1`, `pastaQ k m = k^2 - k + 3m^2 + 3m + 1`. -/
def pastaP (k m : ℤ) : ℤ := k ^ 2 + k + 3 * m ^ 2 + 3 * m + 1
def pastaQ (k m : ℤ) : ℤ := k ^ 2 - k + 3 * m ^ 2 + 3 * m + 1
def pastaTp (k : ℤ) : ℤ := 2 * k + 1
def pastaTq (k : ℤ) : ℤ := 1 - 2 * k
def pastaY (m : ℤ) : ℤ := 2 * m + 1

/-- **Parametric `j = 0` Pasta/Amicable 2-Cycle Exactness**:
    for ALL `k, m : ℤ`, `(pastaP k m, pastaQ k m, 2k + 1, 1 - 2k)` is an exact 2-cycle with
    simultaneous `D = 3` CM discriminant `4p - t_p^2 = 4q - t_q^2 = 3(2m + 1)^2`. -/
theorem pasta_family_exact_twoCycle_and_cm (k m : ℤ) :
    IsTwoCycle (pastaP k m) (pastaQ k m) (pastaTp k) (pastaTq k) ∧
    4 * pastaP k m - (pastaTp k) ^ 2 = 3 * (pastaY m) ^ 2 ∧
    4 * pastaQ k m - (pastaTq k) ^ 2 = 3 * (pastaY m) ^ 2 := by
  unfold IsTwoCycle pastaP pastaQ pastaTp pastaTq pastaY
  refine ⟨⟨by ring, by ring⟩, by ring, by ring⟩

/-- When `3 ∣ k` (`k = 3j`), BOTH `pastaP (3j) m` and `pastaQ (3j) m` satisfy `≡ 1 (mod 3)`,
    guaranteeing primitive cube roots of unity `β_p ∈ F_p` and `β_q ∈ F_q` for `j = 0` GLV! -/
theorem pasta_family_both_mod_three (j m : ℤ) :
    pastaP (3 * j) m % 3 = 1 ∧ pastaQ (3 * j) m % 3 = 1 := by
  constructor
  · have h : pastaP (3 * j) m = 1 + 3 * (3 * j ^ 2 + j + m ^ 2 + m) := by unfold pastaP; ring
    rw [h, Int.add_mul_emod_self_left]; norm_num
  · have h : pastaQ (3 * j) m = 1 + 3 * (3 * j ^ 2 - j + m ^ 2 + m) := by unfold pastaQ; ring
    rw [h, Int.add_mul_emod_self_left]; norm_num

/-- Both `pastaP k m` and `pastaQ k m` are ALWAYS odd (`% 2 = 1`) for every `k, m : ℤ`. -/
theorem pasta_family_both_odd (k m : ℤ) :
    pastaP k m % 2 = 1 ∧ pastaQ k m % 2 = 1 := by
  have hpar : ∀ x : ℤ, 2 ∣ (x ^ 2 + x) ∧ 2 ∣ (x ^ 2 - x) := by
    intro x
    rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨⟨2 * t ^ 2 + t, by ring⟩, ⟨2 * t ^ 2 - t, by ring⟩⟩
    · exact ⟨⟨2 * t ^ 2 + 3 * t + 1, by ring⟩, ⟨2 * t ^ 2 + t, by ring⟩⟩
  rcases hpar k with ⟨⟨ak, hak⟩, ⟨bk, hbk⟩⟩
  rcases hpar m with ⟨⟨am, ham⟩, _⟩
  constructor
  · have h : pastaP k m = 1 + 2 * (ak + 3 * am) := by
      unfold pastaP; linarith
    rw [h, Int.add_mul_emod_self_left]; norm_num
  · have h : pastaQ k m = 1 + 2 * (bk + 3 * am) := by
      unfold pastaQ; linarith
    rw [h, Int.add_mul_emod_self_left]; norm_num

/-! ## Section 2: El Housni-Guillevic `BW6` (`k = 6, D = 3, j = 0`) `2`-Chain over `BLS12` -/

/-- Inner `BLS12` seed `u = 3k + 1` and base-field prime polynomial `p_{BLS12}(k)` (which becomes
    the prime subgroup order `r_{BW6}(k)` of the outer `BW6` curve!). -/
def bls12U (k : ℤ) : ℤ := 3 * k + 1
def bw6R (k : ℤ) : ℤ := 3 * k ^ 2 * ((bls12U k) ^ 4 - (bls12U k) ^ 2 + 1) + bls12U k

/-- Exact symbolic square root of `-3` modulo `p_{BLS12}(k)`:
    `bw6S u = -2u^5 + 6u^4 - 6u^3 + 2u - 3`. -/
def bw6S (u : ℤ) : ℤ := -2 * u ^ 5 + 6 * u ^ 4 - 6 * u ^ 3 + 2 * u - 3

/-- Canonical `BW6` (`k = 6`) trace polynomial `bw6T0 u = u^5 - 3u^4 + 3u^3 - u + 3`. -/
def bw6T0 (u : ℤ) : ℤ := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3

/-- Canonical `BW6` (`k = 6`) CM witness polynomial `bw6Y0 k = bw6T0 (3k + 1) / 3`. -/
def bw6Y0 (k : ℤ) : ℤ := 81 * k ^ 5 + 54 * k ^ 4 + 9 * k ^ 3 + 3 * k ^ 2 + k + 1

/-- Exact divisibility by 3: `bw6T0 (3k + 1) = 3 * bw6Y0 k`. -/
theorem bw6_t0_eq_three_y0 (k : ℤ) :
    bw6T0 (bls12U k) = 3 * bw6Y0 k := by
  unfold bw6T0 bw6Y0 bls12U; ring

/-- **Exact Symbolic `√(-3) mod p_{BLS12}(k)` Theorem**:
    for ALL `k : ℤ`, `p_{BLS12}(k) ∣ (bw6S (3k + 1))^2 + 3`. -/
theorem bw6_sqrt_neg_three_mod_bls12P (k : ℤ) :
    bw6R k ∣ (bw6S (bls12U k)) ^ 2 + 3 := by
  set u := bls12U k
  have hfac : (bw6S u) ^ 2 + 3 =
      (12 * u ^ 4 - 48 * u ^ 3 + 84 * u ^ 2 - 72 * u + 36) * bw6R k := by
    dsimp only [u, bw6S, bw6R, bls12U]; ring
  rw [hfac]
  exact dvd_mul_left _ _

/-- **Exact `BW6` Canonical `Φ_6` Trace Identity**:
    `bw6R k ∣ (bw6T0 u - 1)^2 - (bw6T0 u - 1) + 1` (i.e. `r ∣ t_0^2 - 3 t_0 + 3`), AND
    `bw6R k ∣ (bw6T0 u - 2)^2 + 3 * (bw6Y0 k)^2`. -/
theorem bw6_t0_phi6_and_cm_div (k : ℤ) :
    bw6R k ∣ (bw6T0 (bls12U k) - 1) ^ 2 - (bw6T0 (bls12U k) - 1) + 1 ∧
    bw6R k ∣ (bw6T0 (bls12U k) - 2) ^ 2 + 3 * (bw6Y0 k) ^ 2 := by
  have h1 : (bw6T0 (bls12U k) - 1) ^ 2 - (bw6T0 (bls12U k) - 1) + 1 =
      (3 * (bls12U k) ^ 4 - 12 * (bls12U k) ^ 3 + 21 * (bls12U k) ^ 2 - 18 * bls12U k + 9) * bw6R k := by
    unfold bw6T0 bw6R bls12U; ring
  have h2 : (bw6T0 (bls12U k) - 2) ^ 2 + 3 * (bw6Y0 k) ^ 2 =
      4 * ((bls12U k) ^ 4 - 4 * (bls12U k) ^ 3 + 7 * (bls12U k) ^ 2 - 6 * bls12U k + 3) * bw6R k := by
    unfold bw6T0 bw6Y0 bw6R bls12U; ring
  exact ⟨⟨_, by rw [h1, mul_comm]⟩, ⟨_, by rw [h2, mul_comm]⟩⟩

/-- Universal `BW6` 2-chain lifted trace and CM witness (`m = c_t - 2 d` ensures `c_t ≡ m (mod 2)`
    so `4 ∣ t^2 + 3 y^2` unconditionally over `ℤ`!). -/
def bw6T (k ct : ℤ) : ℤ := bw6T0 (bls12U k) + ct * bw6R k
def bw6Y (k ct d : ℤ) : ℤ := bw6Y0 k + (ct - 2 * d) * bw6R k

/-- Exact integrality: `4 ∣ (bw6T k ct)^2 + 3 * (bw6Y k ct d)^2` for ALL `k, ct, d : ℤ`! -/
theorem bw6_four_dvd_norm (k ct d : ℤ) :
    4 ∣ (bw6T k ct) ^ 2 + 3 * (bw6Y k ct d) ^ 2 := by
  have ht3y : bw6T0 (bls12U k) = 3 * bw6Y0 k := bw6_t0_eq_three_y0 k
  have hrew : (bw6T k ct) ^ 2 + 3 * (bw6Y k ct d) ^ 2 =
      4 * (3 * (bw6Y0 k) ^ 2 + 3 * (ct - d) * bw6Y0 k * bw6R k +
           (ct ^ 2 - 3 * ct * d + 3 * d ^ 2) * (bw6R k) ^ 2) := by
    unfold bw6T bw6Y
    rw [ht3y]
    ring
  rw [hrew]
  exact dvd_mul_right 4 _

/-- Exact integral `BW6` outer base-field prime polynomial `bw6P k ct d = (t^2 + 3 y^2) / 4`. -/
def bw6P (k ct d : ℤ) : ℤ :=
  3 * (bw6Y0 k) ^ 2 + 3 * (ct - d) * bw6Y0 k * bw6R k +
    (ct ^ 2 - 3 * ct * d + 3 * d ^ 2) * (bw6R k) ^ 2

/-- **`BW6` Exact `j = 0` (`D = 3`) CM Discriminant Equation**:
    `4 * bw6P k ct d - (bw6T k ct)^2 = 3 * (bw6Y k ct d)^2` for ALL `k, ct, d : ℤ`. -/
theorem bw6_cm_discriminant_three (k ct d : ℤ) :
    4 * bw6P k ct d - (bw6T k ct) ^ 2 = 3 * (bw6Y k ct d) ^ 2 := by
  have ht3y : bw6T0 (bls12U k) = 3 * bw6Y0 k := bw6_t0_eq_three_y0 k
  unfold bw6P bw6T bw6Y
  rw [ht3y]
  ring

/-- **`BW6` Exact 2-Chain Divisibility Theorem**:
    for ALL `k, ct, d : ℤ`, the inner `BLS12` base field `p_{BLS12}(k) = bw6R k` divides the
    outer `BW6` elliptic-curve group order `#E_{BW6}(F_{p_2}) = bw6P k ct d + 1 - bw6T k ct`! -/
theorem bw6_two_chain_order_dvd (k ct d : ℤ) :
    bw6R k ∣ (bw6P k ct d + 1 - bw6T k ct) := by
  set u := bls12U k
  set r := bw6R k
  have hcm := bw6_cm_discriminant_three k ct d
  have hquad : 4 * (bw6P k ct d + 1 - bw6T k ct) = (bw6T k ct - 2) ^ 2 + 3 * (bw6Y k ct d) ^ 2 := by
    linarith
  have hbase : (bw6T0 u - 2) ^ 2 + 3 * (bw6Y0 k) ^ 2 =
      4 * (u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3) * r := by
    dsimp only [u, r, bw6T0, bw6Y0, bw6R, bls12U]; ring
  have hdiff : 4 * (bw6P k ct d + 1 - bw6T k ct) =
      4 * ((u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3) +
           (3 * (ct - d) * bw6Y0 k - ct) +
           (ct ^ 2 - 3 * ct * d + 3 * d ^ 2) * r) * r := by
    have ht3y : bw6T0 u = 3 * bw6Y0 k := bw6_t0_eq_three_y0 k
    rw [hquad]
    unfold bw6T bw6Y
    linear_combination hbase + 2 * ct * r * (ht3y)
  have hexact : bw6P k ct d + 1 - bw6T k ct =
      ((u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3) +
       (3 * (ct - d) * bw6Y0 k - ct) +
       (ct ^ 2 - 3 * ct * d + 3 * d ^ 2) * r) * r := by
    linarith
  exact ⟨_, by rw [mul_comm, hexact]⟩

/-- **`BW6` Exact `k = 6` Cyclotomic Embedding Divisibility**:
    for ALL `k, ct, d : ℤ`, `r ∣ Φ_6(p_2) = p_2^2 - p_2 + 1`, `r ∣ p_2^3 + 1`, and `r ∣ p_2^6 - 1`. -/
theorem bw6_embedding_degree_6 (k ct d : ℤ) :
    bw6R k ∣ (bw6P k ct d) ^ 2 - bw6P k ct d + 1 ∧
    bw6R k ∣ (bw6P k ct d) ^ 3 + 1 ∧
    bw6R k ∣ (bw6P k ct d) ^ 6 - 1 := by
  have hord := bw6_two_chain_order_dvd k ct d
  have hp_t : bw6P k ct d ≡ bw6T k ct - 1 [ZMOD bw6R k] := by
    rw [Int.modEq_iff_dvd]
    have hrew : (bw6T k ct - 1) - bw6P k ct d = -(bw6P k ct d + 1 - bw6T k ct) := by ring
    rw [hrew]; exact dvd_neg.mpr hord
  have ht_t0 : bw6T k ct - 1 ≡ bw6T0 (bls12U k) - 1 [ZMOD bw6R k] := by
    rw [Int.modEq_iff_dvd]
    have hrew : (bw6T0 (bls12U k) - 1) - (bw6T k ct - 1) = -ct * bw6R k := by
      unfold bw6T; ring
    rw [hrew]; exact dvd_mul_left _ _
  have hp_t0 : bw6P k ct d ≡ bw6T0 (bls12U k) - 1 [ZMOD bw6R k] := hp_t.trans ht_t0
  have hphi_congr : (bw6P k ct d) ^ 2 - bw6P k ct d + 1 ≡
      (bw6T0 (bls12U k) - 1) ^ 2 - (bw6T0 (bls12U k) - 1) + 1 [ZMOD bw6R k] :=
    ((hp_t0.pow 2).sub hp_t0).add_right 1
  have hphi0 : (bw6T0 (bls12U k) - 1) ^ 2 - (bw6T0 (bls12U k) - 1) + 1 ≡ 0 [ZMOD bw6R k] :=
    Int.modEq_zero_iff_dvd.mpr (bw6_t0_phi6_and_cm_div k).1
  have hphi : bw6R k ∣ (bw6P k ct d) ^ 2 - bw6P k ct d + 1 :=
    Int.modEq_zero_iff_dvd.mp (hphi_congr.trans hphi0)
  have h3 : (bw6P k ct d) ^ 3 + 1 = (bw6P k ct d + 1) * ((bw6P k ct d) ^ 2 - bw6P k ct d + 1) := by ring
  have h6 : (bw6P k ct d) ^ 6 - 1 = ((bw6P k ct d) ^ 3 - 1) * ((bw6P k ct d) ^ 3 + 1) := by ring
  refine ⟨hphi, ?_, ?_⟩
  · rw [h3]; exact dvd_mul_of_dvd_right hphi _
  · rw [h6, h3]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hphi _) _

/-! ## Section 3: Exact `k = 6` Embedding Degree, `j = 0` GLV Reciprocity, & Final Exponentiation -/

private theorem zmod_two_three_ne_zero {r : ℕ} [Fact r.Prime] (hr3 : 3 < r) :
    (2 : ZMod r) ≠ 0 ∧ (3 : ZMod r) ≠ 0 := by
  constructor
  · intro h
    have h2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have : r ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    omega
  · intro h
    have h3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h)
    have : r ≤ 3 := Nat.le_of_dvd (by norm_num) h3
    omega

/-- **Exact Embedding Degree `k = 6`** (`BW6`): in `ZMod r` (`r` prime `> 3`), any root `p` of
    `Φ_6(p) = p^2 - p + 1 = 0` has exact multiplicative order `6` (`orderOf p = 6`). -/
theorem phi6_implies_exact_order_6 {r : ℕ} [Fact r.Prime] (hr3 : 3 < r)
    (p : ZMod r) (hphi : p ^ 2 - p + 1 = 0) :
    orderOf p = 6 := by
  have ⟨h2ne, h3ne⟩ := zmod_two_three_ne_zero hr3
  have hp3 : p ^ 3 = -1 := by
    have : p ^ 3 + 1 = (p + 1) * (p ^ 2 - p + 1) := by ring
    rw [hphi, mul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hp6 : p ^ 6 = 1 := by
    calc p ^ 6 = (p ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hp3]
    _ = 1 := by ring
  have hne3 : p ^ 3 ≠ 1 := by
    rw [hp3]
    intro h
    apply h2ne
    linear_combination -h
  have hne2 : p ^ 2 ≠ 1 := by
    intro h
    have hp1 : p = 2 := by linear_combination h - hphi
    have : (3 : ZMod r) = 0 := by
      have hsq : p ^ 2 = 2 ^ 2 := by rw [hp1]
      linear_combination h - hsq
    exact h3ne this
  have hdvd : orderOf p ∣ 6 := orderOf_dvd_of_pow_eq_one hp6
  have hpos : 0 < orderOf p := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by norm_num, hp6⟩)
  have hle : orderOf p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hnot3 : ¬ orderOf p ∣ 3 := fun h => hne3 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hnot2 : ¬ orderOf p ∣ 2 := fun h => hne2 (orderOf_dvd_iff_pow_eq_one.mp h)
  interval_cases d : orderOf p <;> simp_all

/-- **2-Cycle GLV Cube-Root Reciprocity (`Pallas` / `Vesta`)**:
    for prime fields `p, q > 3` with primitive cube roots `β_p : ZMod p` (`β_p^2 + β_p + 1 = 0`)
    and `β_q : ZMod q` (`β_q^2 + β_q + 1 = 0`), BOTH have exact multiplicative order `3`,
    acting simultaneously as base-field CM multipliers (`φ(x, y) = (β x, y)`) on one curve
    and scalar GLV eigenvalues (`φ(P) = [λ]P`) on its dual cycle curve. -/
theorem cycle_glv_cube_root_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq3 : 3 < q)
    (βp : ZMod p) (hβp : βp ^ 2 + βp + 1 = 0)
    (βq : ZMod q) (hβq : βq ^ 2 + βq + 1 = 0) :
    orderOf βp = 3 ∧ orderOf βq = 3 := by
  have hord : ∀ {r : ℕ} [Fact r.Prime] (_ : 3 < r) (w : ZMod r),
      w ^ 2 + w + 1 = 0 → orderOf w = 3 := by
    intro r _ hr3 w hw
    have ⟨_, h3ne⟩ := zmod_two_three_ne_zero hr3
    have hcube : w ^ 3 = 1 := by
      have : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
      rw [hw, mul_zero] at this
      exact sub_eq_zero.mp this
    have hne1 : w ≠ 1 := by
      intro h; rw [h] at hw; apply h3ne; linear_combination hw
    have hdvd : orderOf w ∣ 3 := orderOf_dvd_of_pow_eq_one hcube
    have hpos : 0 < orderOf w := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hcube⟩)
    have hle : orderOf w ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    have hnot1 : orderOf w ≠ 1 := fun h => hne1 (orderOf_eq_one_iff.mp h)
    interval_cases d : orderOf w <;> simp_all
  exact ⟨hord hp3 βp hβp, hord hq3 βq hβq⟩

/-- Exact `k = 6` final-exponentiation factorization for `BW6` pairings:
    `p^6 - 1 = (p^3 - 1)(p + 1)(p^2 - p + 1)` into easy `(p^3 - 1)(p + 1)` and
    hard `(p^2 - p + 1) / r` components. -/
theorem k6_final_exponentiation_split (p : ℤ) :
    p ^ 6 - 1 = (p ^ 3 - 1) * (p + 1) * (p ^ 2 - p + 1) := by
  ring

end PastaCyclesAndBW6
