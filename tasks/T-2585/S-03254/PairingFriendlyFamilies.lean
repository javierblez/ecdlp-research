import Mathlib

/-!
# T-2585: Barreto-Naehrig (BN), BLS12, & BLS24 j = 0 Pairing-Friendly Families —
#         CM D = 3, Exact orderOf = 12/24 Embedding, GLV Order 3, Sextic Twists,
#         Vercauteren Optimal Ate Relation, & Bilinear Pairing DLOG Transport

Standalone Lean 4 + Mathlib formalization (zero `sorry`, zero warnings, strictly
core axioms `propext`, `Classical.choice`, `Quot.sound`):
1. **Barreto-Naehrig (BN, SAC 2005, k = 12, cofactor 1)**:
   - Exact Hasse `p + 1 - t = r`, CM discriminant `4p - t^2 = 3y^2`,
     `p ≡ 1 (mod 6)`, `r ≡ 1 (mod 6)`.
   - Exact GLV eigenvalue factorization `λ^2 + λ + 1 = (36u^2 + 3)r`.
   - Cyclotomic divisibility `r ∣ Φ₁₂(p)`.
   - Exact `G₂` sextic twist order `#E'(F_{p^2}) = (2p - r)r`.
   - Vercauteren Optimal Ate relation `r ∣ 6u + 2 + p - p^2 + p^3`.
2. **BLS12 (k = 12, u = 3k + 1)**:
   - Exact `3p = (u - 1)^2 r + 3u`, Hasse cofactor `h₁ = 3k^2`, CM `4p - t^2 = 3y^2`.
   - Exact GLV identity `λ^2 + λ + 1 = r`, cyclotomic divisibility `r ∣ Φ₁₂(p)`.
   - Exact `G₂` sextic twist cofactor `h₂ = h₁^2 r + 2 h₁ u + h₁ + 1` and final-exponentiation split.
3. **BLS24 (k = 24, u = 3k + 1)**:
   - Exact `3p = (u - 1)^2 r + 3u`, Hasse cofactor `h₁ = 3k^2`, CM `4p - t^2 = 3y^2`.
   - Exact GLV identity `λ^2 + λ + 1 = r`, cyclotomic divisibility `r ∣ Φ₂₄(p)`.
   - Exact quartic-extension `G₂` sextic twist divisibility `r ∣ #E'(F_{p^4})` and final-exp split.
4. **Exact `ZMod r` Order Theorems (`r` prime `> 3`)**:
   - `λ^2 + λ + 1 = 0 → orderOf λ = 3`.
   - `Φ₁₂(p) = 0 → orderOf p = 12`.
   - `Φ₂₄(p) = 0 → orderOf p = 24`.
5. **MOV / Frey-Rück Nondegenerate Bilinear Pairing DLOG Transport Equivalence**:
   - Exact equivalence between prime-order ECDLP in `G₁` and FFDLP in `G_T`.
-/

namespace PairingFriendlyFamilies

/-- 12th cyclotomic polynomial `Φ₁₂(x) = x^4 - x^2 + 1`. -/
def phi12 (x : ℤ) : ℤ := x ^ 4 - x ^ 2 + 1

/-- 24th cyclotomic polynomial `Φ₂₄(x) = x^8 - x^4 + 1`. -/
def phi24 (x : ℤ) : ℤ := x ^ 8 - x ^ 4 + 1

/-- Final-exponentiation algebraic split for `k = 12`:
    `x^12 - 1 = (x^6 - 1) * (x^2 + 1) * Φ₁₂(x)`. -/
theorem final_exp_split_12 (x : ℤ) :
    x ^ 12 - 1 = (x ^ 6 - 1) * (x ^ 2 + 1) * phi12 x := by
  unfold phi12; ring

/-- Final-exponentiation algebraic split for `k = 24`:
    `x^24 - 1 = (x^12 - 1) * (x^4 + 1) * Φ₂₄(x)`. -/
theorem final_exp_split_24 (x : ℤ) :
    x ^ 24 - 1 = (x ^ 12 - 1) * (x ^ 4 + 1) * phi24 x := by
  unfold phi24; ring

-- ============================================================================
-- Section 1: Barreto-Naehrig (BN, SAC 2005, k = 12, Cofactor 1)
-- ============================================================================

section BN

def bnP (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def bnR (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
def bnT (u : ℤ) : ℤ := 6 * u ^ 2 + 1
def bnY (u : ℤ) : ℤ := 6 * u ^ 2 + 4 * u + 1
def bnLam (u : ℤ) : ℤ := 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Frobenius trace over `F_{p^2}`: `t₂ = t^2 - 2p`. -/
def bnT2 (u : ℤ) : ℤ := (bnT u) ^ 2 - 2 * bnP u

/-- CM y-parameter over `F_{p^2}`: `y₂ = t * y`, satisfying `4p^2 - t₂^2 = 3 y₂^2`. -/
def bnY2 (u : ℤ) : ℤ := bnT u * bnY u

/-- Exact BN Hasse identity (cofactor 1): `p + 1 - t = r`. -/
theorem bn_hasse (u : ℤ) : bnP u + 1 - bnT u = bnR u := by
  unfold bnP bnT bnR; ring

/-- Exact BN CM discriminant `D = 3`: `4p - t^2 = 3y^2`. -/
theorem bn_cm_discriminant (u : ℤ) : 4 * bnP u - (bnT u) ^ 2 = 3 * (bnY u) ^ 2 := by
  unfold bnP bnT bnY; ring

/-- Exact BN `F_{p^2}` CM identity: `4p^2 - t₂^2 = 3 y₂^2`. -/
theorem bn_cm_discriminant_fp2 (u : ℤ) : 4 * (bnP u) ^ 2 - (bnT2 u) ^ 2 = 3 * (bnY2 u) ^ 2 := by
  unfold bnT2 bnY2 bnP bnT bnY; ring

/-- `p(u) ≡ 1 (mod 6)`. -/
theorem bn_p_mod_six (u : ℤ) : 6 ∣ (bnP u - 1) := by
  refine ⟨6 * u ^ 4 + 6 * u ^ 3 + 4 * u ^ 2 + u, ?_⟩
  unfold bnP; ring

/-- `r(u) ≡ 1 (mod 6)`. -/
theorem bn_r_mod_six (u : ℤ) : 6 ∣ (bnR u - 1) := by
  refine ⟨6 * u ^ 4 + 6 * u ^ 3 + 3 * u ^ 2 + u, ?_⟩
  unfold bnR; ring

/-- Exact BN GLV eigenvalue factorization: `λ^2 + λ + 1 = (36u^2 + 3) * r`. -/
theorem bn_glv_factorization (u : ℤ) :
    (bnLam u) ^ 2 + bnLam u + 1 = (36 * u ^ 2 + 3) * bnR u := by
  unfold bnLam bnR; ring

/-- `p(u) ≡ 6u^2 (mod r(u))`. -/
theorem bn_p_modEq_six_u_sq (u : ℤ) : bnP u ≡ 6 * u ^ 2 [ZMOD bnR u] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-1, ?_⟩
  unfold bnP bnR; ring

/-- Exact BN cyclotomic divisibility `r(u) ∣ Φ₁₂(p(u))`. -/
theorem bn_cyclotomic12_div (u : ℤ) : bnR u ∣ phi12 (bnP u) := by
  have hp : bnP u ≡ 6 * u ^ 2 [ZMOD bnR u] := bn_p_modEq_six_u_sq u
  have hphi : phi12 (bnP u) ≡ phi12 (6 * u ^ 2) [ZMOD bnR u] := by
    unfold phi12
    exact ((hp.pow 4).sub (hp.pow 2)).add Int.ModEq.rfl
  have hbase : bnR u ∣ phi12 (6 * u ^ 2) := by
    refine ⟨36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1, ?_⟩
    unfold phi12 bnR; ring
  have hzero : phi12 (6 * u ^ 2) ≡ 0 [ZMOD bnR u] := Int.modEq_zero_iff_dvd.mpr hbase
  exact Int.modEq_zero_iff_dvd.mp (hphi.trans hzero)

/-- Exact parity of BN `G₂` sextic twist trace `t₂ + 3 y₂`. -/
theorem bn_g2_twist_trace_even (u : ℤ) :
    bnT2 u + 3 * bnY2 u = 2 * ((bnP u) ^ 2 + 1 - (2 * bnP u - bnR u) * bnR u) := by
  unfold bnT2 bnY2 bnP bnT bnY bnR; ring

/-- Exact BN `G₂` sextic twist order `#E'(F_{p^2}) = p^2 + 1 - (t₂ + 3 y₂)/2 = (2p - r) * r`. -/
theorem bn_g2_sextic_twist_order (u : ℤ) :
    (bnP u) ^ 2 + 1 - (bnT2 u + 3 * bnY2 u) / 2 = (2 * bnP u - bnR u) * bnR u := by
  rw [bn_g2_twist_trace_even u, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  ring

/-- Exact Vercauteren Optimal Ate relation: `r(u) ∣ 6u + 2 + p(u) - p(u)^2 + p(u)^3`. -/
theorem bn_vercauteren_optimal_ate (u : ℤ) :
    bnR u ∣ (6 * u + 2 + bnP u - (bnP u) ^ 2 + (bnP u) ^ 3) := by
  have hp : bnP u ≡ 6 * u ^ 2 [ZMOD bnR u] := bn_p_modEq_six_u_sq u
  have hmod : 6 * u + 2 + bnP u - (bnP u) ^ 2 + (bnP u) ^ 3 ≡
      6 * u + 2 + 6 * u ^ 2 - (6 * u ^ 2) ^ 2 + (6 * u ^ 2) ^ 3 [ZMOD bnR u] :=
    (((Int.ModEq.rfl.add hp).sub (hp.pow 2)).add (hp.pow 3))
  have hzero : 6 * u + 2 + 6 * u ^ 2 - (6 * u ^ 2) ^ 2 + (6 * u ^ 2) ^ 3 ≡ 0 [ZMOD bnR u] :=
    Int.modEq_zero_iff_dvd.mpr ⟨6 * u ^ 2 - 6 * u + 2, by unfold bnR; ring⟩
  exact Int.modEq_zero_iff_dvd.mp (hmod.trans hzero)

end BN

-- ============================================================================
-- Section 2: BLS12 (k = 12, u = 3k + 1)
-- ============================================================================

section BLS12

def bls12U (k : ℤ) : ℤ := 3 * k + 1
def bls12R (k : ℤ) : ℤ := phi12 (bls12U k)
def bls12H1 (k : ℤ) : ℤ := 3 * k ^ 2
def bls12P (k : ℤ) : ℤ := bls12H1 k * bls12R k + bls12U k
def bls12T (k : ℤ) : ℤ := bls12U k + 1
def bls12Y (k : ℤ) : ℤ := k * (2 * (bls12U k) ^ 2 - 1)
def bls12Lam (k : ℤ) : ℤ := (bls12U k) ^ 2 - 1
def bls12T2 (k : ℤ) : ℤ := (bls12T k) ^ 2 - 2 * bls12P k
def bls12Y2 (k : ℤ) : ℤ := bls12T k * bls12Y k
def bls12H2 (k : ℤ) : ℤ :=
  (bls12H1 k) ^ 2 * bls12R k + 2 * bls12H1 k * bls12U k + bls12H1 k + 1

/-- Exact BLS12 integer field-prime identity: `3p = (u - 1)^2 * r + 3u`. -/
theorem bls12_three_p_identity (k : ℤ) :
    3 * bls12P k = (bls12U k - 1) ^ 2 * bls12R k + 3 * bls12U k := by
  unfold bls12P bls12H1 bls12U; ring

/-- Exact BLS12 Hasse cofactor identity: `p + 1 - t = h₁ * r` with `h₁ = 3k^2`. -/
theorem bls12_hasse (k : ℤ) : bls12P k + 1 - bls12T k = bls12H1 k * bls12R k := by
  unfold bls12P bls12T; ring

/-- Exact BLS12 CM discriminant `D = 3`: `4p - t^2 = 3y^2`. -/
theorem bls12_cm_discriminant (k : ℤ) :
    4 * bls12P k - (bls12T k) ^ 2 = 3 * (bls12Y k) ^ 2 := by
  unfold bls12P bls12H1 bls12R phi12 bls12T bls12Y bls12U; ring

/-- Exact BLS12 GLV eigenvalue identity: `λ^2 + λ + 1 = r`. -/
theorem bls12_glv_identity (k : ℤ) :
    (bls12Lam k) ^ 2 + bls12Lam k + 1 = bls12R k := by
  unfold bls12Lam bls12R phi12; ring

/-- `p(k) ≡ u(k) (mod r(k))`. -/
theorem bls12_p_modEq_u (k : ℤ) : bls12P k ≡ bls12U k [ZMOD bls12R k] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-bls12H1 k, ?_⟩
  unfold bls12P; ring

/-- Exact BLS12 cyclotomic divisibility `r ∣ Φ₁₂(p)`. -/
theorem bls12_cyclotomic12_div (k : ℤ) : bls12R k ∣ phi12 (bls12P k) := by
  have hp := bls12_p_modEq_u k
  have hphi : phi12 (bls12P k) ≡ phi12 (bls12U k) [ZMOD bls12R k] := by
    unfold phi12
    exact ((hp.pow 4).sub (hp.pow 2)).add Int.ModEq.rfl
  have hzero : phi12 (bls12U k) ≡ 0 [ZMOD bls12R k] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_refl (bls12R k))
  exact Int.modEq_zero_iff_dvd.mp (hphi.trans hzero)

/-- Exact BLS12 final-exponentiation divisibility: `r ∣ p^12 - 1`. -/
theorem bls12_final_exp_div (k : ℤ) : bls12R k ∣ ((bls12P k) ^ 12 - 1) := by
  rw [final_exp_split_12]
  exact dvd_mul_of_dvd_right (bls12_cyclotomic12_div k) _

/-- Exact parity of BLS12 `G₂` sextic twist trace `t₂ - 3 y₂`. -/
theorem bls12_g2_twist_trace_even (k : ℤ) :
    bls12T2 k - 3 * bls12Y2 k = 2 * ((bls12P k) ^ 2 + 1 - bls12H2 k * bls12R k) := by
  unfold bls12T2 bls12Y2 bls12T bls12Y bls12H2 bls12P bls12H1 bls12R phi12 bls12U; ring

/-- Exact BLS12 `G₂` sextic twist order `#E'(F_{p^2}) = p^2 + 1 - (t₂ - 3 y₂)/2 = h₂ * r`,
    with `h₂ = h₁^2 r + 2 h₁ u + h₁ + 1`. -/
theorem bls12_g2_sextic_twist_order (k : ℤ) :
    (bls12P k) ^ 2 + 1 - (bls12T2 k - 3 * bls12Y2 k) / 2 = bls12H2 k * bls12R k := by
  rw [bls12_g2_twist_trace_even k, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  ring

end BLS12

-- ============================================================================
-- Section 3: BLS24 (k = 24, u = 3k + 1)
-- ============================================================================

section BLS24

def bls24U (k : ℤ) : ℤ := 3 * k + 1
def bls24R (k : ℤ) : ℤ := phi24 (bls24U k)
def bls24H1 (k : ℤ) : ℤ := 3 * k ^ 2
def bls24P (k : ℤ) : ℤ := bls24H1 k * bls24R k + bls24U k
def bls24T (k : ℤ) : ℤ := bls24U k + 1
def bls24Y (k : ℤ) : ℤ := k * (2 * (bls24U k) ^ 4 - 1)
def bls24Lam (k : ℤ) : ℤ := (bls24U k) ^ 4 - 1
def bls24T2 (k : ℤ) : ℤ := (bls24T k) ^ 2 - 2 * bls24P k
def bls24Y2 (k : ℤ) : ℤ := bls24T k * bls24Y k
def bls24T4 (k : ℤ) : ℤ := (bls24T2 k) ^ 2 - 2 * (bls24P k) ^ 2
def bls24Y4 (k : ℤ) : ℤ := bls24T2 k * bls24Y2 k

/-- Exact BLS24 integer field-prime identity: `3p = (u - 1)^2 * r + 3u`. -/
theorem bls24_three_p_identity (k : ℤ) :
    3 * bls24P k = (bls24U k - 1) ^ 2 * bls24R k + 3 * bls24U k := by
  unfold bls24P bls24H1 bls24U; ring

/-- Exact BLS24 Hasse cofactor identity: `p + 1 - t = h₁ * r` with `h₁ = 3k^2`. -/
theorem bls24_hasse (k : ℤ) : bls24P k + 1 - bls24T k = bls24H1 k * bls24R k := by
  unfold bls24P bls24T; ring

/-- Exact BLS24 CM discriminant `D = 3`: `4p - t^2 = 3y^2`. -/
theorem bls24_cm_discriminant (k : ℤ) :
    4 * bls24P k - (bls24T k) ^ 2 = 3 * (bls24Y k) ^ 2 := by
  unfold bls24P bls24H1 bls24R phi24 bls24T bls24Y bls24U; ring

/-- Exact BLS24 `F_{p^4}` CM identity: `4p^4 - t₄^2 = 3 y₄^2`. -/
theorem bls24_cm_discriminant_fp4 (k : ℤ) :
    4 * (bls24P k) ^ 4 - (bls24T4 k) ^ 2 = 3 * (bls24Y4 k) ^ 2 := by
  have h1 : 4 * bls24P k - (bls24T k) ^ 2 = 3 * (bls24Y k) ^ 2 := bls24_cm_discriminant k
  have h2 : 4 * (bls24P k) ^ 2 - (bls24T2 k) ^ 2 = 3 * (bls24Y2 k) ^ 2 := by
    unfold bls24T2 bls24Y2
    linear_combination (bls24T k) ^ 2 * h1
  unfold bls24T4 bls24Y4
  linear_combination (bls24T2 k) ^ 2 * h2

/-- Exact BLS24 GLV eigenvalue identity: `λ^2 + λ + 1 = r`. -/
theorem bls24_glv_identity (k : ℤ) :
    (bls24Lam k) ^ 2 + bls24Lam k + 1 = bls24R k := by
  unfold bls24Lam bls24R phi24; ring

/-- `p(k) ≡ u(k) (mod r(k))`. -/
theorem bls24_p_modEq_u (k : ℤ) : bls24P k ≡ bls24U k [ZMOD bls24R k] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-bls24H1 k, ?_⟩
  unfold bls24P; ring

/-- Exact BLS24 cyclotomic divisibility `r ∣ Φ₂₄(p)`. -/
theorem bls24_cyclotomic24_div (k : ℤ) : bls24R k ∣ phi24 (bls24P k) := by
  have hp := bls24_p_modEq_u k
  have hphi : phi24 (bls24P k) ≡ phi24 (bls24U k) [ZMOD bls24R k] := by
    unfold phi24
    exact ((hp.pow 8).sub (hp.pow 4)).add Int.ModEq.rfl
  have hzero : phi24 (bls24U k) ≡ 0 [ZMOD bls24R k] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_refl (bls24R k))
  exact Int.modEq_zero_iff_dvd.mp (hphi.trans hzero)

/-- Exact BLS24 final-exponentiation divisibility: `r ∣ p^24 - 1`. -/
theorem bls24_final_exp_div (k : ℤ) : bls24R k ∣ ((bls24P k) ^ 24 - 1) := by
  rw [final_exp_split_24]
  exact dvd_mul_of_dvd_right (bls24_cyclotomic24_div k) _

/-- `bls24R k` is always odd (`r = u^8 - u^4 + 1 ≡ 1 (mod 2)`). -/
theorem bls24_r_odd (k : ℤ) : bls24R k % 2 = 1 := by
  unfold bls24R phi24 bls24U
  have hpar : (3 * k + 1) ^ 8 - (3 * k + 1) ^ 4 + 1 =
      2 * ((((3 * k + 1) ^ 4 * ((3 * k + 1) ^ 4 - 1)) / 2)) + 1 := by
    have heven : 2 ∣ (3 * k + 1) ^ 4 * ((3 * k + 1) ^ 4 - 1) := by
      rcases Int.even_or_odd (3 * k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨(m + m) ^ 3 * m * ((3 * k + 1) ^ 4 - 1), ?_⟩
        rw [hm]; ring
      · have hodd : (3 * k + 1) ^ 4 - 1 = 2 * (8 * m ^ 4 + 16 * m ^ 3 + 12 * m ^ 2 + 4 * m) := by
          rw [hm]; ring
        refine ⟨(3 * k + 1) ^ 4 * (8 * m ^ 4 + 16 * m ^ 3 + 12 * m ^ 2 + 4 * m), ?_⟩
        rw [hodd]; ring
    have hmul := Int.mul_ediv_cancel' heven
    linarith
  omega

/-- Exact parity of BLS24 quartic-extension `G₂` sextic twist trace `t₄ - 3 y₄`. -/
theorem bls24_g2_twist_trace_even (k : ℤ) : 2 ∣ (bls24T4 k - 3 * bls24Y4 k) := by
  have hcm := bls24_cm_discriminant_fp4 k
  have hsq : 2 ∣ ((bls24T4 k) ^ 2 - (3 * bls24Y4 k) ^ 2) := by
    refine ⟨2 * (bls24P k) ^ 4 - 6 * (bls24Y4 k) ^ 2, ?_⟩
    linear_combination -hcm
  have hsub : (bls24T4 k) ^ 2 - (3 * bls24Y4 k) ^ 2 =
      (bls24T4 k - 3 * bls24Y4 k) * (bls24T4 k + 3 * bls24Y4 k) := by ring
  rw [hsub] at hsq
  have hprime2 : Prime (2 : ℤ) := Int.prime_two
  rcases hprime2.dvd_or_dvd hsq with h | h
  · exact h
  · rcases h with ⟨q, hq⟩
    refine ⟨q - 3 * bls24Y4 k, ?_⟩
    linarith

/-- Exact BLS24 quartic-extension `G₂` sextic twist divisibility:
    `r ∣ #E'(F_{p^4}) = p^4 + 1 - (t₄ - 3 y₄) / 2`. -/
theorem bls24_g2_sextic_twist_div (k : ℤ) :
    bls24R k ∣ ((bls24P k) ^ 4 + 1 - (bls24T4 k - 3 * bls24Y4 k) / 2) := by
  set u := bls24U k
  set r := bls24R k
  have hp : bls24P k ≡ u [ZMOD r] := bls24_p_modEq_u k
  have ht : bls24T k ≡ u + 1 [ZMOD r] := Int.ModEq.rfl
  have ht2 : bls24T2 k ≡ u ^ 2 + 1 [ZMOD r] := by
    unfold bls24T2
    have h1 : (bls24T k) ^ 2 - 2 * bls24P k ≡ (u + 1) ^ 2 - 2 * u [ZMOD r] :=
      (ht.pow 2).sub (Int.ModEq.rfl.mul hp)
    have h2 : (u + 1) ^ 2 - 2 * u = u ^ 2 + 1 := by ring
    rwa [h2] at h1
  have ht4 : bls24T4 k ≡ u ^ 4 + 1 [ZMOD r] := by
    unfold bls24T4
    have h1 : (bls24T2 k) ^ 2 - 2 * (bls24P k) ^ 2 ≡ (u ^ 2 + 1) ^ 2 - 2 * u ^ 2 [ZMOD r] :=
      (ht2.pow 2).sub (Int.ModEq.rfl.mul (hp.pow 2))
    have h2 : (u ^ 2 + 1) ^ 2 - 2 * u ^ 2 = u ^ 4 + 1 := by ring
    rwa [h2] at h1
  have h3y : 3 * bls24Y k = (u - 1) * (2 * u ^ 4 - 1) := by
    unfold bls24Y u bls24U; ring
  have h3y4 : 3 * bls24Y4 k ≡ -(u ^ 4 + 1) [ZMOD r] := by
    have hmul : 3 * bls24Y4 k = bls24T2 k * (bls24T k * (3 * bls24Y k)) := by
      unfold bls24Y4 bls24Y2; ring
    rw [hmul, h3y]
    have h1 : bls24T2 k * (bls24T k * ((u - 1) * (2 * u ^ 4 - 1))) ≡
        (u ^ 2 + 1) * ((u + 1) * ((u - 1) * (2 * u ^ 4 - 1))) [ZMOD r] :=
      ht2.mul (ht.mul Int.ModEq.rfl)
    have h2 : (u ^ 2 + 1) * ((u + 1) * ((u - 1) * (2 * u ^ 4 - 1))) - (-(u ^ 4 + 1)) =
        2 * r := by
      unfold r bls24R phi24; ring
    have h3 : (u ^ 2 + 1) * ((u + 1) * ((u - 1) * (2 * u ^ 4 - 1))) ≡ -(u ^ 4 + 1) [ZMOD r] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-2, ?_⟩
      linarith
    exact h1.trans h3
  have h2div : r ∣ (2 * ((bls24P k) ^ 4 + 1) - (bls24T4 k - 3 * bls24Y4 k)) := by
    have hmod : 2 * ((bls24P k) ^ 4 + 1) - (bls24T4 k - 3 * bls24Y4 k) ≡
        2 * (u ^ 4 + 1) - ((u ^ 4 + 1) - (-(u ^ 4 + 1))) [ZMOD r] :=
      (Int.ModEq.rfl.mul ((hp.pow 4).add Int.ModEq.rfl)).sub (ht4.sub h3y4)
    have h0 : 2 * (u ^ 4 + 1) - ((u ^ 4 + 1) - (-(u ^ 4 + 1))) = 0 := by ring
    rw [h0] at hmod
    exact Int.modEq_zero_iff_dvd.mp hmod
  have heven := bls24_g2_twist_trace_even k
  have htwice : 2 * ((bls24P k) ^ 4 + 1 - (bls24T4 k - 3 * bls24Y4 k) / 2) =
      2 * ((bls24P k) ^ 4 + 1) - (bls24T4 k - 3 * bls24Y4 k) := by
    have hcancel := Int.mul_ediv_cancel' heven
    linarith
  rw [← htwice] at h2div
  have hcop : IsCoprime r 2 := by
    have hodd := bls24_r_odd k
    refine ⟨1, -(r / 2), ?_⟩
    omega
  exact hcop.dvd_of_dvd_mul_left h2div

end BLS24

-- ============================================================================
-- Section 4: Exact ZMod r Orders (orderOf = 3, 12, 24) for Prime r > 3
-- ============================================================================

section ExactZModOrders

variable {r : ℕ} [Fact r.Prime]

/-- For prime `r > 3`, `(2 : ZMod r) ≠ 0`. -/
theorem two_ne_zero_zmod (hr3 : 3 < r) : (2 : ZMod r) ≠ 0 := by
  intro h0
  have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h0
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For prime `r > 3`, `(3 : ZMod r) ≠ 0`. -/
theorem three_ne_zero_zmod (hr3 : 3 < r) : (3 : ZMod r) ≠ 0 := by
  intro h0
  have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h0
  have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- **Exact GLV eigenvalue order 3**:
    for prime `r > 3` and `λ : ZMod r` satisfying `λ^2 + λ + 1 = 0`, `orderOf λ = 3`. -/
theorem orderOf_eq_three_of_cyclotomic3 (hr3 : 3 < r) (lam : ZMod r)
    (hlam : lam ^ 2 + lam + 1 = 0) :
    orderOf lam = 3 := by
  have hcube : lam ^ 3 = 1 := by
    have h1 : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
    rw [hlam, mul_zero] at h1
    exact sub_eq_zero.mp h1
  have hdvd : orderOf lam ∣ 3 := orderOf_dvd_of_pow_eq_one hcube
  have hne1 : lam ≠ 1 := by
    intro h1
    rw [h1] at hlam
    have h3 : (3 : ZMod r) = 0 := by linear_combination hlam
    exact three_ne_zero_zmod hr3 h3
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with hord1 | hord3
  · exact absurd (orderOf_eq_one_iff.mp hord1) hne1
  · exact hord3

/-- **Exact embedding degree 12**:
    for prime `r > 3` and `p : ZMod r` satisfying `Φ₁₂(p) = p^4 - p^2 + 1 = 0`,
    `orderOf p = 12`. -/
theorem orderOf_eq_twelve_of_cyclotomic12 (hr3 : 3 < r) (p : ZMod r)
    (hphi : p ^ 4 - p ^ 2 + 1 = 0) :
    orderOf p = 12 := by
  have hp6 : p ^ 6 = -1 := by
    have h1 : p ^ 6 + 1 = (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by ring
    rw [hphi, mul_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hp12 : p ^ 12 = 1 := by
    calc p ^ 12 = (p ^ 6) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hp6]
      _ = 1 := by ring
  have hdvd : orderOf p ∣ 12 := orderOf_dvd_of_pow_eq_one hp12
  have hnot6 : ¬ orderOf p ∣ 6 := by
    intro h6
    have hp6_one : p ^ 6 = 1 := orderOf_dvd_iff_pow_eq_one.mp h6
    have h2 : (2 : ZMod r) = 0 := by
      have : (1 : ZMod r) = -1 := hp6_one.symm.trans hp6
      linear_combination this
    exact two_ne_zero_zmod hr3 h2
  have hnot4 : ¬ orderOf p ∣ 4 := by
    intro h4
    have hp4_one : p ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp h4
    have hp2_two : p ^ 2 = 2 := by linear_combination hp4_one - hphi
    have h3 : (3 : ZMod r) = 0 := by
      have hsq : p ^ 4 = (p ^ 2) ^ 2 := by ring
      rw [hp4_one, hp2_two] at hsq
      linear_combination -hsq
    exact three_ne_zero_zmod hr3 h3
  have hpos : 0 < orderOf p := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf p ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf p
  · exact absurd (by decide : 1 ∣ 6) hnot6
  · exact absurd (by decide : 2 ∣ 6) hnot6
  · exact absurd (by decide : 3 ∣ 6) hnot6
  · exact absurd (by decide : 4 ∣ 4) hnot4
  · exact absurd hdvd (by decide)
  · exact absurd (by decide : 6 ∣ 6) hnot6
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · rfl

/-- **Exact embedding degree 24**:
    for prime `r > 3` and `p : ZMod r` satisfying `Φ₂₄(p) = p^8 - p^4 + 1 = 0`,
    `orderOf p = 24`. -/
theorem orderOf_eq_twentyfour_of_cyclotomic24 (hr3 : 3 < r) (p : ZMod r)
    (hphi : p ^ 8 - p ^ 4 + 1 = 0) :
    orderOf p = 24 := by
  have hp12 : p ^ 12 = -1 := by
    have h1 : p ^ 12 + 1 = (p ^ 4 + 1) * (p ^ 8 - p ^ 4 + 1) := by ring
    rw [hphi, mul_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hp24 : p ^ 24 = 1 := by
    calc p ^ 24 = (p ^ 12) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hp12]
      _ = 1 := by ring
  have hdvd : orderOf p ∣ 24 := orderOf_dvd_of_pow_eq_one hp24
  have hnot12 : ¬ orderOf p ∣ 12 := by
    intro h12
    have hp12_one : p ^ 12 = 1 := orderOf_dvd_iff_pow_eq_one.mp h12
    have h2 : (2 : ZMod r) = 0 := by
      have : (1 : ZMod r) = -1 := hp12_one.symm.trans hp12
      linear_combination this
    exact two_ne_zero_zmod hr3 h2
  have hnot8 : ¬ orderOf p ∣ 8 := by
    intro h8
    have hp8_one : p ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp h8
    have hp4_two : p ^ 4 = 2 := by linear_combination hp8_one - hphi
    have h3 : (3 : ZMod r) = 0 := by
      have hsq : p ^ 8 = (p ^ 4) ^ 2 := by ring
      rw [hp8_one, hp4_two] at hsq
      linear_combination -hsq
    exact three_ne_zero_zmod hr3 h3
  have hpos : 0 < orderOf p := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf p ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf p
  · exact absurd (by decide : 1 ∣ 12) hnot12
  · exact absurd (by decide : 2 ∣ 12) hnot12
  · exact absurd (by decide : 3 ∣ 12) hnot12
  · exact absurd (by decide : 4 ∣ 12) hnot12
  · exact absurd hdvd (by decide)
  · exact absurd (by decide : 6 ∣ 12) hnot12
  · exact absurd hdvd (by decide)
  · exact absurd (by decide : 8 ∣ 8) hnot8
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd (by decide : 12 ∣ 12) hnot12
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · rfl

end ExactZModOrders

-- ============================================================================
-- Section 5: MOV / Frey-Rück Bilinear Pairing DLOG Transport Equivalence
-- ============================================================================

section PairingDLOGTransport

variable {r : ℕ} [Fact r.Prime]
variable {G₁ G₂ G_T : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup G_T]

/-- A bilinear pairing `e : G₁ → G₂ → G_T` sending addition in `G₁` and `G₂`
    to multiplication in `G_T`. -/
structure BilinearPairing (G₁ G₂ G_T : Type*) [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup G_T] where
  pair : G₁ → G₂ → G_T
  map_add_left : ∀ a b : G₁, ∀ q : G₂, pair (a + b) q = pair a q * pair b q
  map_add_right : ∀ p : G₁, ∀ c d : G₂, pair p (c + d) = pair p c * pair p d

/-- Left `ℕ`-scalar linearity of a bilinear pairing: `e(n • P, Q) = e(P, Q)^n`. -/
theorem pairing_nsmul_left (e : BilinearPairing G₁ G₂ G_T) (P : G₁) (Q : G₂) (n : ℕ) :
    e.pair (n • P) Q = (e.pair P Q) ^ n := by
  induction n with
  | zero =>
    have h0 : e.pair 0 Q = e.pair 0 Q * e.pair 0 Q := by
      have := e.map_add_left 0 0 Q
      simpa using this
    have h1 : e.pair 0 Q = 1 := by
      have := congrArg (fun x => (e.pair 0 Q)⁻¹ * x) h0
      simpa [mul_assoc] using this.symm
    simpa using h1
  | succ k ih =>
    rw [succ_nsmul, e.map_add_left, ih, pow_succ]

/-- Right `ℕ`-scalar linearity of a bilinear pairing: `e(P, n • Q) = e(P, Q)^n`. -/
theorem pairing_nsmul_right (e : BilinearPairing G₁ G₂ G_T) (P : G₁) (Q : G₂) (n : ℕ) :
    e.pair P (n • Q) = (e.pair P Q) ^ n := by
  induction n with
  | zero =>
    have h0 : e.pair P 0 = e.pair P 0 * e.pair P 0 := by
      have := e.map_add_right P 0 0
      simpa using this
    have h1 : e.pair P 0 = 1 := by
      have := congrArg (fun x => (e.pair P 0)⁻¹ * x) h0
      simpa [mul_assoc] using this.symm
    simpa using h1
  | succ k ih =>
    rw [succ_nsmul, e.map_add_right, ih, pow_succ]

/-- Nondegenerate prime-order pairing target generator `g = e(P, Q)` has exact order `r`. -/
theorem pairing_target_order (e : BilinearPairing G₁ G₂ G_T) (P : G₁) (Q : G₂)
    (hordP : r • P = 0) (hnondeg : e.pair P Q ≠ 1) :
    orderOf (e.pair P Q) = r := by
  have hpowr : (e.pair P Q) ^ r = 1 := by
    rw [← pairing_nsmul_left e P Q r, hordP]
    have h0 := pairing_nsmul_left e P Q 0
    simpa using h0
  have hdvd : orderOf (e.pair P Q) ∣ r := orderOf_dvd_of_pow_eq_one hpowr
  rcases (Nat.dvd_prime (Fact.out : r.Prime)).mp hdvd with h1 | hr
  · exact absurd (orderOf_eq_one_iff.mp h1) hnondeg
  · exact hr

/-- **MOV / Frey-Rück Bilinear Pairing DLOG Transport Equivalence**:
    for a prime-order subgroup `<P> ⊆ G₁` (`r • P = 0`, `P ≠ 0`) and a nondegenerate
    bilinear pairing `e(P, Q) ≠ 1` into `G_T`, for every `x, n : ZMod r`,
    `n.val • P = x.val • P ↔ e(x.val • P, Q) = e(P, Q) ^ n.val` (exact reduction of
    ECDLP in `G₁` to FFDLP in `G_T = μ_r ⊆ F_{p^k}*`). -/
theorem pairing_dlog_transport_equiv (e : BilinearPairing G₁ G₂ G_T)
    (P : G₁) (Q : G₂) (hordP : r • P = 0) (hnondeg : e.pair P Q ≠ 1)
    (x n : ZMod r) :
    n.val • P = x.val • P ↔ e.pair (x.val • P) Q = (e.pair P Q) ^ n.val := by
  constructor
  · intro h
    rw [← h, pairing_nsmul_left]
  · intro h
    rw [pairing_nsmul_left] at h
    have hordg : orderOf (e.pair P Q) = r := pairing_target_order e P Q hordP hnondeg
    have hmod_g : x.val ≡ n.val [MOD orderOf (e.pair P Q)] := pow_eq_pow_iff_modEq.mp h
    have hmod : x.val ≡ n.val [MOD r] := by rwa [hordg] at hmod_g
    have hxeqn : x.val = n.val := by
      have hxlt : x.val < r := ZMod.val_lt x
      have hnlt : n.val < r := ZMod.val_lt n
      rw [Nat.ModEq, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hnlt] at hmod
      exact hmod
    rw [hxeqn]

end PairingDLOGTransport

end PairingFriendlyFamilies
