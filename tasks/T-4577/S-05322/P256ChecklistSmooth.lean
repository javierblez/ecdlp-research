import Mathlib

/-!
# P-256 explicit smooth-split and Frobenius arithmetic profile

Standalone arithmetic checklist profile for the explicit NIST P-256 constants
`p`, `n`, and Frobenius trace `t = p + 1 - n`:

* exact prime factorizations of `p - 1` and `p + 1` with prime-factor
  certificates for the displayed odd/cofactor factors;
* smooth parts and their bit/cube-root inequalities;
* explicit low-degree Frobenius-eigenvalue flags modulo `3, 5, 7, 11, 13`.

The primality of `p` and `n` themselves is certified in the companion explicit
embedding-degree profile.  This file records smooth-split/Frobenius arithmetic
only and asserts no attack or security conclusion.
-/

namespace P256SmoothChecklist

def p : ℕ := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

def n : ℕ := 115792089210356248762697446949407573529996955224135760342422259061068512044369

def trace : ℤ := (p : ℤ) + 1 - (n : ℤ)

/-! ## `p - 1` and `p + 1` factorizations -/

theorem p_sub_one_factorization :
    p - 1 = 2 * 3 * 5 ^ 2 * 17 * 257 * 641 * 1531 * 65537 * 490463 * 6700417 *
      835945042244614951780389953367877943453916927241 := by
  norm_num [p]

theorem p_sub_one_large_factor_prime :
    Nat.Prime 835945042244614951780389953367877943453916927241 := by
  primality (cert := .witnesses [
    .lucas { root := 11, primeFactors := [2, 3, 5, 774023187263532362759620327192479577272145303] },
    .lucas { root := 2, primeFactors := [2] },
    .lucas { root := 2, primeFactors := [2] },
    .lucas { root := 3, primeFactors := [2, 3, 2411, 34282281433, 11290956913871, 46076956964474543] },
    .lucas { root := 6, primeFactors := [2, 5, 241] },
    .lucas { root := 7, primeFactors := [2, 3, 5] },
    .lucas { root := 17, primeFactors := [2, 3, 7, 204061199] },
    .lucas { root := 3, primeFactors := [2, 3] },
    .lucas { root := 11, primeFactors := [2, 11, 23, 107, 3769] },
    .lucas { root := 2, primeFactors := [2, 5] },
    .lucas { root := 5, primeFactors := [2, 11] },
    .lucas { root := 2, primeFactors := [2, 53] },
    .lucas { root := 2, primeFactors := [2, 13] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 7, primeFactors := [2, 3, 157] },
    .lucas { root := 5, primeFactors := [2, 3, 13] },
    .lucas { root := 13, primeFactors := [2, 5, 17, 66417393611] },
    .lucas { root := 3, primeFactors := [2] },
    .lucas { root := 6, primeFactors := [2, 5, 53, 173, 197, 3677] },
    .lucas { root := 2, primeFactors := [2, 43] },
    .lucas { root := 3, primeFactors := [2, 3, 7] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 2, primeFactors := [2, 919] },
    .lucas { root := 7, primeFactors := [2, 3, 17] },
    .lucas { root := 5, primeFactors := [2, 23, 18169, 78283, 704251] },
    .lucas { root := 11, primeFactors := [2, 3, 757] },
    .lucas { root := 2, primeFactors := [2, 3, 7] },
    .lucas { root := 3, primeFactors := [2, 3, 4349] },
    .lucas { root := 2, primeFactors := [2, 1087] },
    .lucas { root := 3, primeFactors := [2, 3, 181] },
    .lucas { root := 2, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 313] },
    .lucas { root := 10, primeFactors := [2, 3, 13] },
  ])

def smoothPart : ℕ :=
  2 * 3 * 5 ^ 2 * 17 * 257 * 641 * 1531 * 65537 * 490463 * 6700417

theorem p_sub_one_factorization_smooth :
    p - 1 = smoothPart * 835945042244614951780389953367877943453916927241 := by
  rw [p_sub_one_factorization]
  unfold smoothPart
  ring

theorem smoothPart_dvd : smoothPart ∣ p - 1 := by
  rw [p_sub_one_factorization]
  exact dvd_mul_right _ _

theorem smoothPart_gt_two_pow_96 : 2 ^ 96 < smoothPart := by
  decide

theorem smoothPart_lt_two_pow_97 : smoothPart < 2 ^ 97 := by
  unfold smoothPart
  norm_num

theorem smoothPart_cubed_gt_p : p < smoothPart ^ 3 := by
  decide

theorem smoothPart_pow_gt_p {m : ℕ} (hm : 3 ≤ m) : p < smoothPart ^ m := by
  have h1 : 1 ≤ smoothPart := by unfold smoothPart; norm_num
  exact lt_of_lt_of_le smoothPart_cubed_gt_p (pow_le_pow_right₀ h1 hm)

theorem p_add_one_factorization :
    p + 1 = 2 ^ 96 * 7 * 274177 * 67280421310721 *
      11318308927973941931404914103 := by
  norm_num [p]

theorem p_add_one_large_factor_prime :
    Nat.Prime 11318308927973941931404914103 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 515429, 76101647, 48091396373659] },
    .lucas { root := 2, primeFactors := [2] },
    .lucas { root := 2, primeFactors := [2, 128857] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 13, 59] },
    .lucas { root := 3, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2, 29] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 5, primeFactors := [2, 38050823] },
    .lucas { root := 5, primeFactors := [2, 421, 45191] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 7] },
    .lucas { root := 2, primeFactors := [2] },
    .lucas { root := 11, primeFactors := [2, 5, 4519] },
    .lucas { root := 3, primeFactors := [2, 3, 251] },
    .lucas { root := 6, primeFactors := [2, 5] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 80961946757] },
    .lucas { root := 2, primeFactors := [2, 5] },
    .lucas { root := 2, primeFactors := [2, 107, 1777, 106451] },
    .lucas { root := 2, primeFactors := [2, 53] },
    .lucas { root := 2, primeFactors := [2, 13] },
    .lucas { root := 5, primeFactors := [2, 3, 37] },
    .lucas { root := 2, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2, 5, 2129] },
    .lucas { root := 3, primeFactors := [2, 7, 19] },
    .lucas { root := 2, primeFactors := [2, 3] },
  ])

theorem p_add_one_mid_factor_prime : Nat.Prime 67280421310721 := by
  primality (cert := .witnesses [
.lucas { root := 5, primeFactors := [2, 3, 347] },
.lucas { root := 2, primeFactors := [2, 5, 16657] },
.lucas { root := 3, primeFactors := [2, 3, 166571] },
.lucas { root := 3, primeFactors := [2, 5, 47, 373, 2998279] },
.lucas { root := 11, primeFactors := [2, 3, 5] },
.lucas { root := 2, primeFactors := [2, 17, 229, 1201] },
.lucas { root := 2, primeFactors := [2, 5, 9350987] },
.lucas { root := 2, primeFactors := [2, 5, 7, 17, 29, 311] },
.lucas { root := 5, primeFactors := [2, 311245691] },
.lucas { root := 7, primeFactors := [2, 3, 5, 263] },
.lucas { root := 11, primeFactors := [2, 5, 31, 337] },
.lucas { root := 2, primeFactors := [2, 19, 104471] },
.lucas { root := 19, primeFactors := [2, 126241, 3969899] },
.lucas { root := 14, primeFactors := [2, 7, 53, 661] },
.lucas { root := 14, primeFactors := [2, 3, 727] },
.lucas { root := 5, primeFactors := [2, 3, 17449] },
.lucas { root := 2, primeFactors := [2, 3, 5, 17] },
.lucas { root := 3, primeFactors := [2] },
])

theorem p_add_one_small_factor_prime : Nat.Prime 274177 := by
  norm_num

theorem p_add_one_factorization_prime :
    Nat.Prime 7 ∧ Nat.Prime 274177 ∧ Nat.Prime 67280421310721 ∧
      Nat.Prime 11318308927973941931404914103 :=
  ⟨by norm_num, p_add_one_small_factor_prime, p_add_one_mid_factor_prime,
    p_add_one_large_factor_prime⟩

def pPlusOneFullSmoothPart : ℕ :=
  2 ^ 96 * 7 * 274177 * 67280421310721

theorem p_add_one_full_smooth_factorization :
    p + 1 = pPlusOneFullSmoothPart * 11318308927973941931404914103 := by
  rw [p_add_one_factorization]
  unfold pPlusOneFullSmoothPart
  ring

theorem two_pow_162_lt_pPlusOneFullSmoothPart :
    2 ^ 162 < pPlusOneFullSmoothPart := by
  unfold pPlusOneFullSmoothPart
  norm_num

theorem pPlusOneFullSmoothPart_lt_two_pow_163 :
    pPlusOneFullSmoothPart < 2 ^ 163 := by
  unfold pPlusOneFullSmoothPart
  norm_num

theorem pPlusOneFullSmoothPart_cubed_gt_p :
    p < pPlusOneFullSmoothPart ^ 3 := by
  unfold pPlusOneFullSmoothPart p
  norm_num

/-! ## Low-degree Frobenius-eigenvalue flags -/

def HasFrobeniusEigenvalue (p : ℕ) (t : ℤ) (ell : ℕ) : Prop :=
  ∃ lam : ZMod ell, lam ^ 2 - (t : ZMod ell) * lam + (p : ZMod ell) = 0

theorem p256_frob_eigenvalue_3 : HasFrobeniusEigenvalue p trace 3 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem p256_frob_eigenvalue_5 : HasFrobeniusEigenvalue p trace 5 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem p256_no_frob_eigenvalue_7 : ¬ HasFrobeniusEigenvalue p trace 7 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem p256_frob_eigenvalue_11 : HasFrobeniusEigenvalue p trace 11 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem p256_frob_eigenvalue_13 : HasFrobeniusEigenvalue p trace 13 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

end P256SmoothChecklist
