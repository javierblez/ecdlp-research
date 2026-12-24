import Mathlib.Tactic

open Polynomial

namespace ECDLP.R389J0

/-- The KSS18 polynomial `u(x) = x^4 + 16 x`. -/
noncomputable def U : Polynomial ℤ := X ^ 4 + 16 * X

/-- The cleared-denominator KSS18 subgroup-order polynomial
`R(x) = 343 r(x) = x^6 + 37 x^3 + 343`. -/
noncomputable def R : Polynomial ℤ := X ^ 6 + 37 * X ^ 3 + 343

/-- H3: exact KSS18 cyclotomic identities. -/
theorem H3 :
    U ^ 3 + 343 * (X ^ 3 + 18) = (X ^ 6 + 11 * X ^ 3 + 18) * R ∧
    (-(X ^ 3 + 18)) ^ 2 - (-(X ^ 3 + 18)) + 1 = R ∧
    R ∣ (U ^ 6 - 343 * U ^ 3 + 343 ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold U R
    ring
  · unfold R
    ring
  · unfold U R
    use (X ^ 6 + 11 * X ^ 3 + 18) ^ 2 * (X ^ 6 + 37 * X ^ 3 + 343)
      + 686 * (X ^ 6 + 11 * X ^ 3 + 18) * (-(X ^ 3 + 18))
      - 343 * (X ^ 6 + 11 * X ^ 3 + 18)
      + 343 ^ 2
    ring

/-- Pointwise form of H3 over an arbitrary commutative ring. -/
theorem H3_eval {K : Type*} [CommRing K] (x : K) :
    let u : K := x ^ 4 + 16 * x
    let r : K := x ^ 6 + 37 * x ^ 3 + 343
    u ^ 3 + 343 * (x ^ 3 + 18) = (x ^ 6 + 11 * x ^ 3 + 18) * r ∧
    (-(x ^ 3 + 18)) ^ 2 - (-(x ^ 3 + 18)) + 1 = r ∧
    r ∣ (u ^ 6 - 343 * u ^ 3 + 343 ^ 2) := by
  intro u r
  refine ⟨?_, ?_, ?_⟩
  · dsimp [u, r]
    ring
  · dsimp [r]
    ring
  · dsimp [u, r]
    use (x ^ 6 + 11 * x ^ 3 + 18) ^ 2 * (x ^ 6 + 37 * x ^ 3 + 343)
      + 686 * (x ^ 6 + 11 * x ^ 3 + 18) * (-(x ^ 3 + 18))
      - 343 * (x ^ 6 + 11 * x ^ 3 + 18)
      + 343 ^ 2
    ring

/-- The scaled KSS18 prime polynomial `P(x) = 21 p(x)`. -/
noncomputable def P : Polynomial ℚ :=
  X ^ 8 + 5 * X ^ 7 + 7 * X ^ 6 + 37 * X ^ 5 + 188 * X ^ 4
    + 259 * X ^ 3 + 343 * X ^ 2 + 1763 * X + 2401

/-- The KSS18 prime polynomial `p(x) = P(x) / 21`. -/
noncomputable def pKSS : Polynomial ℚ := C (1 / 21 : ℚ) * P

/-- The cleared-denominator order polynomial over `ℚ`. -/
noncomputable def RQ : Polynomial ℚ := X ^ 6 + 37 * X ^ 3 + 343

/-- The KSS18 subgroup-order polynomial `r(x) = R(x) / 343`. -/
noncomputable def rKSS : Polynomial ℚ := C (1 / 343 : ℚ) * RQ

/-- Exact decomposition `21 p(x) = 3 u(x) + (x^2 + 5 x + 7) R(x)`. -/
lemma P_decomp :
    P = 3 * (X ^ 4 + 16 * X) + (X ^ 2 + 5 * X + 7) * RQ := by
  unfold P RQ
  ring

/-- `R | u^6 - 343 u^3 + 343^2` over `ℚ`. -/
lemma RQ_dvd_A :
    RQ ∣ ((X ^ 4 + 16 * X) ^ 6 - 343 * (X ^ 4 + 16 * X) ^ 3 + 343 ^ 2) := by
  unfold RQ
  use (X ^ 6 + 11 * X ^ 3 + 18) ^ 2 * (X ^ 6 + 37 * X ^ 3 + 343)
    + 686 * (X ^ 6 + 11 * X ^ 3 + 18) * (-(X ^ 3 + 18))
    - 343 * (X ^ 6 + 11 * X ^ 3 + 18)
    + 343 ^ 2
  ring

/-- `7 p(x) = C(1/3) P(x)` over `ℚ[X]`. -/
lemma seven_pKSS_eq : (7 : Polynomial ℚ) * pKSS = C (1 / 3 : ℚ) * P := by
  unfold pKSS
  rw [show (7 : Polynomial ℚ) = C (7 : ℚ) by rfl, ← mul_assoc, ← C_mul]
  norm_num

/-- `R | (7 p - u)`. -/
lemma RQ_dvd_7p_sub_U : RQ ∣ (7 * pKSS - (X ^ 4 + 16 * X)) := by
  have hdecomp : 7 * pKSS - (X ^ 4 + 16 * X)
      = C (1 / 3 : ℚ) * (X ^ 2 + 5 * X + 7) * RQ := by
    calc
      7 * pKSS - (X ^ 4 + 16 * X)
          = C (1 / 3 : ℚ) * P - (X ^ 4 + 16 * X) := by rw [seven_pKSS_eq]
      _ = C (1 / 3 : ℚ) * (3 * (X ^ 4 + 16 * X)
            + (X ^ 2 + 5 * X + 7) * RQ) - (X ^ 4 + 16 * X) := by rw [P_decomp]
      _ = (C (1 / 3 : ℚ) * (3 : Polynomial ℚ) - 1) * (X ^ 4 + 16 * X)
            + C (1 / 3 : ℚ) * (X ^ 2 + 5 * X + 7) * RQ := by ring
      _ = C (1 / 3 : ℚ) * (X ^ 2 + 5 * X + 7) * RQ := by
            rw [show (3 : Polynomial ℚ) = C (3 : ℚ) by rfl, ← C_mul]
            norm_num
  use C (1 / 3 : ℚ) * (X ^ 2 + 5 * X + 7)
  rw [hdecomp, mul_comm]

/-- `R | 7^6 * (p^6 - p^3 + 1)`. -/
lemma RQ_dvd_seven_pow_phi18 :
    RQ ∣ (7 : Polynomial ℚ) ^ 6 * (pKSS ^ 6 - pKSS ^ 3 + 1) := by
  have hsub := RQ_dvd_7p_sub_U
  have h3 : RQ ∣ (7 * pKSS) ^ 3 - (X ^ 4 + 16 * X) ^ 3 := by
    refine dvd_trans hsub ?_
    use (7 * pKSS) ^ 2 + (7 * pKSS) * (X ^ 4 + 16 * X) + (X ^ 4 + 16 * X) ^ 2
    ring
  have h6 : RQ ∣ (7 * pKSS) ^ 6 - (X ^ 4 + 16 * X) ^ 6 := by
    refine dvd_trans hsub ?_
    use (7 * pKSS) ^ 5 + (7 * pKSS) ^ 4 * (X ^ 4 + 16 * X)
      + (7 * pKSS) ^ 3 * (X ^ 4 + 16 * X) ^ 2
      + (7 * pKSS) ^ 2 * (X ^ 4 + 16 * X) ^ 3
      + (7 * pKSS) * (X ^ 4 + 16 * X) ^ 4
      + (X ^ 4 + 16 * X) ^ 5
    ring
  have hA := RQ_dvd_A
  have hsum : RQ ∣ ((7 * pKSS) ^ 6 - (X ^ 4 + 16 * X) ^ 6)
      - 343 * ((7 * pKSS) ^ 3 - (X ^ 4 + 16 * X) ^ 3)
      + ((X ^ 4 + 16 * X) ^ 6 - 343 * (X ^ 4 + 16 * X) ^ 3 + 343 ^ 2) := by
    exact (h6.sub (dvd_mul_of_dvd_right h3 343)).add hA
  convert hsum using 1
  ring

/-- Cancellation of the nonzero constant `7^6` in `ℚ[X]`. -/
lemma RQ_dvd_phi18 : RQ ∣ (pKSS ^ 6 - pKSS ^ 3 + 1) := by
  rcases RQ_dvd_seven_pow_phi18 with ⟨Q, hQ⟩
  have hc : C ((7 : ℚ) ^ 6)⁻¹ * ((7 : Polynomial ℚ) ^ 6) = 1 := by
    rw [show (7 : Polynomial ℚ) = C (7 : ℚ) by rfl, ← C_pow, ← C_mul]
    norm_num
  refine ⟨C ((7 : ℚ) ^ 6)⁻¹ * Q, ?_⟩
  calc
    pKSS ^ 6 - pKSS ^ 3 + 1
        = (C ((7 : ℚ) ^ 6)⁻¹ * (7 : Polynomial ℚ) ^ 6) *
            (pKSS ^ 6 - pKSS ^ 3 + 1) := by rw [hc, one_mul]
    _ = C ((7 : ℚ) ^ 6)⁻¹ * ((7 : Polynomial ℚ) ^ 6 *
            (pKSS ^ 6 - pKSS ^ 3 + 1)) := by ring
    _ = C ((7 : ℚ) ^ 6)⁻¹ * (RQ * Q) := by rw [hQ]
    _ = RQ * (C ((7 : ℚ) ^ 6)⁻¹ * Q) := by ring

/-- The KSS18 embedding-degree divisibility `r(x) | Phi_18(p(x))`. -/
theorem kss18_r_dvd_phi18 :
    rKSS ∣ (pKSS ^ 6 - pKSS ^ 3 + 1) := by
  have hr_dvd_RQ : rKSS ∣ RQ := by
    have hcoef : C (1 / 343 : ℚ) * C (343 : ℚ) = 1 := by
      rw [← C_mul]
      norm_num
    refine ⟨C (343 : ℚ), ?_⟩
    unfold rKSS
    calc
      RQ = (1 : Polynomial ℚ) * RQ := (one_mul RQ).symm
      _ = (C (1 / 343 : ℚ) * C (343 : ℚ)) * RQ := by rw [hcoef]
      _ = C (1 / 343 : ℚ) * RQ * C (343 : ℚ) := by ring
  exact dvd_trans hr_dvd_RQ RQ_dvd_phi18

/-- Combined H3 statement including the KSS18 `Phi_18` divisibility over `ℚ[X]`. -/
theorem H3_phi18 :
    (U ^ 3 + 343 * (X ^ 3 + 18) = (X ^ 6 + 11 * X ^ 3 + 18) * R ∧
      (-(X ^ 3 + 18)) ^ 2 - (-(X ^ 3 + 18)) + 1 = R ∧
      R ∣ (U ^ 6 - 343 * U ^ 3 + 343 ^ 2)) ∧
    rKSS ∣ (pKSS ^ 6 - pKSS ^ 3 + 1) :=
  ⟨H3, kss18_r_dvd_phi18⟩

end ECDLP.R389J0
