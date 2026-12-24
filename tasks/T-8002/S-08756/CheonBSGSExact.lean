import Mathlib

/-!
# T-8002: Exact Two-Stage Cheon `d ∣ (r - 1)` BSGS Group Equations & U-Curve Optimality

Formalizes the exact algebraic correctness of Cheon's two-stage auxiliary-input
DLP solver on an abstract prime-order additive group `E` (such as `E(𝔽_p)`):
1. `cheon_stage1_zmod` & `cheon_stage1_group`: Stage 1 exponent reduction
   `α^d = (g^d)^k0` in `ZMod r` and `[(g^d)^k0] G = [α^d] G` in `E`.
2. `cheon_stage2_zmod` & `cheon_stage2_group`: Stage 2 bridge `H = [g^k0] G`
   satisfies `[(g^q)^k1] H = [α] G` in `E`.
3. `cheon_bsgs_collision_iff`: Exact BSGS baby/giant match equivalence
   `ζ^j = target * (ζ^(i * m))⁻¹ ↔ ζ^(i * m + j) = target` in `ZMod r`.
4. `cheon_u_curve_lower_bound` & `cheon_u_curve_min_iff`: Real AM-GM U-curve
   proof that `(√(r/d) + √d)^2 ≥ 4 * √r` with equality iff `d = √r`.
5. `cheon_t8002_curve_divisibility`: Concrete arithmetic identities for the
   T-8002 24-bit curve (`p = 16758943`, `r = 16760833`, `4096 ∣ r - 1`).
-/

namespace CheonBSGSExact

private lemma zmod_val_mul_nsmul {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E]
    (G : E) (hord : r • G = 0) (a b : ZMod r) :
    (a * b).val • G = a.val • (b.val • G) := by
  have hmod : (a * b).val = (a.val * b.val) % r := ZMod.val_mul a b
  have hzero : (r * ((a.val * b.val) / r)) • G = 0 := by
    rw [mul_nsmul, hord, smul_zero]
  have hdm : r * ((a.val * b.val) / r) + (a.val * b.val) % r = a.val * b.val :=
    Nat.div_add_mod (a.val * b.val) r
  calc
    (a * b).val • G
        = ((a.val * b.val) % r) • G := by rw [hmod]
    _ = (r * ((a.val * b.val) / r)) • G + ((a.val * b.val) % r) • G := by
          rw [hzero, zero_add]
    _ = (r * ((a.val * b.val) / r) + (a.val * b.val) % r) • G := by
          rw [add_nsmul]
    _ = (a.val * b.val) • G := by rw [hdm]
    _ = a.val • (b.val • G) := by rw [mul_comm, mul_nsmul]

/-- **Stage 1 (`ZMod r`)**: if `r` is prime, `r - 1 = d * q`, `g ≠ 0` in `ZMod r`,
and `α = g ^ (k0 + q * k1)`, then `α ^ d = (g ^ d) ^ k0`. -/
theorem cheon_stage1_zmod {r : ℕ} [Fact r.Prime] (d q k0 k1 : ℕ)
    (hN : r - 1 = d * q) (g : ZMod r) (hg : g ≠ 0) :
    (g ^ (k0 + q * k1)) ^ d = (g ^ d) ^ k0 := by
  have hflt : g ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg
  calc
    (g ^ (k0 + q * k1)) ^ d
        = g ^ (k0 * d + (d * q) * k1) := by
          rw [← pow_mul]
          congr 1
          ring
    _ = g ^ (k0 * d) * (g ^ (d * q)) ^ k1 := by
          rw [pow_add, pow_mul g (d * q) k1]
    _ = g ^ (d * k0) * (g ^ (r - 1)) ^ k1 := by
          rw [mul_comm k0 d, ← hN]
    _ = (g ^ d) ^ k0 := by
          rw [hflt, one_pow, mul_one, pow_mul]

/-- **Stage 1 (group equation)**: in any `AddCommGroup E` with `r • G = 0`,
`[(g ^ d) ^ k0] G = [α ^ d] G`, proving Stage 1 BSGS on `(G, P_d)` recovers `k0`. -/
theorem cheon_stage1_group {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E]
    (G : E) (d q k0 k1 : ℕ) (hN : r - 1 = d * q) (g : ZMod r) (hg : g ≠ 0) :
    (((g ^ (k0 + q * k1)) ^ d).val) • G = (((g ^ d) ^ k0).val) • G := by
  rw [cheon_stage1_zmod d q k0 k1 hN g hg]

/-- **Stage 2 (`ZMod r`)**: `g ^ (k0 + q * k1) = (g ^ q) ^ k1 * g ^ k0`. -/
theorem cheon_stage2_zmod {r : ℕ} (q k0 k1 : ℕ) (g : ZMod r) :
    g ^ (k0 + q * k1) = (g ^ q) ^ k1 * g ^ k0 := by
  rw [pow_add, pow_mul, mul_comm]

/-- **Stage 2 (group equation)**: in any `AddCommGroup E` with `r • G = 0`,
setting `H = [(g ^ k0).val] G`, we have `[((g ^ q) ^ k1).val] H = [α.val] G`,
proving Stage 2 BSGS on `(H, P_1)` recovers `k1` and exact `α = g^(k0 + q*k1)`. -/
theorem cheon_stage2_group {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E]
    (G : E) (hord : r • G = 0) (q k0 k1 : ℕ) (g : ZMod r) :
    (((g ^ q) ^ k1).val) • ((g ^ k0).val • G) = (g ^ (k0 + q * k1)).val • G := by
  rw [cheon_stage2_zmod q k0 k1 g, zmod_val_mul_nsmul G hord]

/-- **BSGS multiplicative-subgroup collision equivalence**: in `ZMod r` (`r` prime)
for `ζ ≠ 0`, a baby-step / giant-step match `ζ ^ j = target * (ζ ^ (i * m))⁻¹`
holds if and only if `ζ ^ (i * m + j) = target`. -/
theorem cheon_bsgs_collision_iff {r : ℕ} [Fact r.Prime] (ζ target : ZMod r)
    (hζ : ζ ≠ 0) (i m j : ℕ) :
    ζ ^ j = target * (ζ ^ (i * m))⁻¹ ↔ ζ ^ (i * m + j) = target := by
  have hpow : ζ ^ (i * m) ≠ 0 := pow_ne_zero (i * m) hζ
  constructor
  · intro h
    calc
      ζ ^ (i * m + j) = ζ ^ (i * m) * ζ ^ j := pow_add ζ (i * m) j
      _ = ζ ^ (i * m) * (target * (ζ ^ (i * m))⁻¹) := by rw [h]
      _ = target * (ζ ^ (i * m) * (ζ ^ (i * m))⁻¹) := by ring
      _ = target := by rw [mul_inv_cancel₀ hpow, mul_one]
  · intro h
    calc
      ζ ^ j = (ζ ^ (i * m) * ζ ^ j) * (ζ ^ (i * m))⁻¹ := by
        rw [mul_comm (ζ ^ (i * m)), mul_assoc, mul_inv_cancel₀ hpow, mul_one]
      _ = ζ ^ (i * m + j) * (ζ ^ (i * m))⁻¹ := by rw [pow_add]
      _ = target * (ζ ^ (i * m))⁻¹ := by rw [h]

/-- **Cheon U-curve AM-GM lower bound**: for all real `r > 0` and `d > 0`,
`(√(r / d) + √d)^2 ≥ 4 * √r`, establishing the `2 * r^(1/4)` complexity floor. -/
theorem cheon_u_curve_lower_bound (r d : ℝ) (hr : 0 ≤ r) (hd : 0 < d) :
    4 * Real.sqrt r ≤ (Real.sqrt (r / d) + Real.sqrt d) ^ 2 := by
  have hprod : Real.sqrt (r / d) * Real.sqrt d = Real.sqrt r := by
    rw [← Real.sqrt_mul (div_nonneg hr (le_of_lt hd)), div_mul_cancel₀ r (ne_of_gt hd)]
  have hsq : 0 ≤ (Real.sqrt (r / d) - Real.sqrt d) ^ 2 := sq_nonneg _
  nlinarith [hprod, hsq]

/-- **Cheon U-curve unique minimum**: for `r > 0` and `d > 0`,
`(√(r / d) + √d)^2 = 4 * √r` if and only if `d = √r`. -/
theorem cheon_u_curve_min_iff (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    (Real.sqrt (r / d) + Real.sqrt d) ^ 2 = 4 * Real.sqrt r ↔ d = Real.sqrt r := by
  have hprod : Real.sqrt (r / d) * Real.sqrt d = Real.sqrt r := by
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt hr) (le_of_lt hd)), div_mul_cancel₀ r (ne_of_gt hd)]
  have hdiff_id : (Real.sqrt (r / d) + Real.sqrt d) ^ 2 - 4 * Real.sqrt r =
      (Real.sqrt (r / d) - Real.sqrt d) ^ 2 := by
    nlinarith [hprod]
  constructor
  · intro heq
    have hzero : (Real.sqrt (r / d) - Real.sqrt d) ^ 2 = 0 := by linarith [hdiff_id, heq]
    have hsub : Real.sqrt (r / d) = Real.sqrt d := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    have hsq_eq : r / d = d := by
      have h1 := congrArg (fun x => x ^ 2) hsub
      simpa [Real.sq_sqrt (div_nonneg (le_of_lt hr) (le_of_lt hd)),
             Real.sq_sqrt (le_of_lt hd)] using h1
    have hd2 : d ^ 2 = r := by
      have := (div_eq_iff (ne_of_gt hd)).mp hsq_eq
      nlinarith
    have hsqrt_d2 : Real.sqrt (d ^ 2) = d := Real.sqrt_sq (le_of_lt hd)
    rw [← hsqrt_d2, hd2]
  · intro hdeq
    have hdiv : r / d = d := by
      rw [hdeq, div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hr))]
      exact (Real.mul_self_sqrt (le_of_lt hr)).symm
    have hsub : Real.sqrt (r / d) - Real.sqrt d = 0 := by rw [hdiv, sub_self]
    rw [hsub] at hdiff_id
    norm_num at hdiff_id
    linarith

/-- **T-8002 concrete 24-bit curve parameters**: certifies `4096 ∣ (r - 1)`,
`16384 ∣ (r - 1)`, balanced `d = 4096, q = 4092`, and Hasse interval
`(p + 1 - r)^2 < 4 * p` for `p = 16758943`, `r = 16760833`. -/
theorem cheon_t8002_curve_divisibility :
    4096 * 4092 = 16760833 - 1 ∧
    16384 * 1023 = 16760833 - 1 ∧
    ((16758943 : ℤ) + 1 - 16760833) ^ 2 < 4 * (16758943 : ℤ) := by
  norm_num

end CheonBSGSExact
