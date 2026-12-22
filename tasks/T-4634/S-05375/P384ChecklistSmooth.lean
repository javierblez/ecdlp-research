import Mathlib

/-!
# P-384 explicit smooth-split and Frobenius arithmetic checklist profile

Standalone arithmetic comparison profile for the explicit NIST P-384 constants
`p`, `n`, and trace `t = p + 1 - n`: exact `p ± 1` factorizations with Lucas
prime certificates for the displayed large factors, smooth-part bit ranges and
cube-root thresholds, and the absence of Frobenius-eigenvalue roots modulo
`3, 5, 7, 11, 13` for both the main curve and its quadratic twist.  Primality
of `p` and `n` themselves is certified in the companion P-384 embedding
profile.  No attack or security claim is made.
-/

namespace P384SmoothChecklist

def p : ℕ :=
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319

def n : ℕ :=
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643

def trace : ℤ := (p : ℤ) + 1 - (n : ℤ)

def twistOrder : ℕ := 2 * p + 2 - n

def frobeniusDisc : ℤ := trace ^ 2 - 4 * (p : ℤ)

def smoothMinus : ℕ := 2 * 19 * 67

def smoothPlus : ℕ :=
  8294852539983051000582603300801325694509059208642560

def pMinusFactor : ℕ := 807145746439

def pMinusLargeFactor : ℕ :=
  19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097

def pPlusFactor : ℕ := 22253377

def pPlusLargeFactor : ℕ :=
  213458640757090462592068633975230757544124954331352889061

theorem pMinusFactor_prime : Nat.Prime pMinusFactor := by
  unfold pMinusFactor
  primality (cert := .witnesses [
.lucas { root := 3, primeFactors := [2, 3, 47, 2862218959] },
.lucas { root := 3, primeFactors := [2, 3, 157, 1373, 2213] },
.lucas { root := 2, primeFactors := [2, 7, 79] },
.lucas { root := 2, primeFactors := [2, 7] },
  ])

theorem pMinusLargeFactor_prime : Nat.Prime pMinusLargeFactor := by
  unfold pMinusLargeFactor
  primality (cert := .witnesses [
.lucas { root := 3, primeFactors := [2, 11, 8389, 38557, 312289, 1357291859799823621, 529709925838459440593, 12397338596863679689524759770405177749801411] },
.lucas { root := 2, primeFactors := [2, 3, 5, 413244619895455989650825325680172591660047] },
.lucas { root := 5, primeFactors := [2, 17, 97, 6051631, 20705423504133292078628634597817] },
.lucas { root := 5, primeFactors := [2, 3, 862725979338887169942859774909] },
.lucas { root := 2, primeFactors := [2, 3, 23964610537191310276190549303] },
.lucas { root := 5, primeFactors := [2, 336757, 35581458644053887931343] },
.lucas { root := 5, primeFactors := [2, 17, 41, 568151, 44925942675193] },
.lucas { root := 3, primeFactors := [2, 7, 181, 105957871, 246608641] },
.lucas { root := 2, primeFactors := [2, 3, 5, 67, 6317, 53448597593] },
.lucas { root := 5, primeFactors := [2, 3, 3517, 532247449] },
.lucas { root := 3, primeFactors := [2, 13, 513928823] },
.lucas { root := 7, primeFactors := [2, 3, 61, 363557] },
.lucas { root := 5, primeFactors := [2, 11, 59, 599, 661] },
.lucas { root := 19, primeFactors := [2, 3, 5, 21407] },
.lucas { root := 3, primeFactors := [2, 3, 5, 19, 211, 881] },
.lucas { root := 6, primeFactors := [2, 3, 5, 13, 59, 263] },
.lucas { root := 17, primeFactors := [2, 5, 11, 1033] },
.lucas { root := 2, primeFactors := [2, 97, 937] },
.lucas { root := 2, primeFactors := [2, 3, 7, 19, 211] },
.lucas { root := 14, primeFactors := [2, 3, 3253] },
.lucas { root := 2, primeFactors := [2, 3, 7, 17] },
.lucas { root := 5, primeFactors := [2, 7, 11, 139] },
.lucas { root := 6, primeFactors := [2, 3, 233] },
.lucas { root := 2, primeFactors := [2, 1579] },
.lucas { root := 2, primeFactors := [2, 3, 293] },
.lucas { root := 2, primeFactors := [2, 3, 271] },
.lucas { root := 3, primeFactors := [2, 3, 263] },
.lucas { root := 5, primeFactors := [2, 3, 43] },
  ])

theorem pPlusFactor_prime : Nat.Prime pPlusFactor := by
  unfold pPlusFactor
  primality (cert := .witnesses [
.lucas { root := 5, primeFactors := [2, 3, 115903] },
.lucas { root := 3, primeFactors := [2, 3, 47, 137] },
  ])

theorem pPlusLargeFactor_prime : Nat.Prime pPlusLargeFactor := by
  unfold pPlusLargeFactor
  primality (cert := .witnesses [
.lucas { root := 2, primeFactors := [2, 3, 5, 97, 678294558765353, 3600627530956393507, 15017381855038411573] },
.lucas { root := 5, primeFactors := [2, 3, 19, 79, 197, 90631, 46697033] },
.lucas { root := 5, primeFactors := [2, 3, 31, 1193, 1018021, 15939257] },
.lucas { root := 3, primeFactors := [2, 31, 1523, 1795836313] },
.lucas { root := 7, primeFactors := [2, 3, 53, 103, 1523] },
.lucas { root := 3, primeFactors := [2, 41, 142369] },
.lucas { root := 3, primeFactors := [2, 1992407] },
.lucas { root := 5, primeFactors := [2, 13, 76631] },
.lucas { root := 10, primeFactors := [2, 3, 5, 19, 47] },
.lucas { root := 11, primeFactors := [2, 3, 1483] },
.lucas { root := 3, primeFactors := [2, 3, 5, 19, 53] },
.lucas { root := 7, primeFactors := [2, 5, 79, 97] },
.lucas { root := 2, primeFactors := [2, 761] },
.lucas { root := 2, primeFactors := [2, 3, 13, 19] },
.lucas { root := 3, primeFactors := [2, 149] },
  ])

theorem p_sub_one_factorization :
    p - 1 = smoothMinus * pMinusFactor * pMinusLargeFactor := by
  unfold p smoothMinus pMinusFactor pMinusLargeFactor
  norm_num

theorem p_add_one_factorization :
    p + 1 = smoothPlus * pPlusFactor * pPlusLargeFactor := by
  unfold p smoothPlus pPlusFactor pPlusLargeFactor
  norm_num

theorem smoothMinus_dvd : smoothMinus ∣ p - 1 := by
  unfold smoothMinus p
  norm_num

theorem smoothPlus_dvd : smoothPlus ∣ p + 1 := by
  unfold smoothPlus p
  norm_num

theorem two_pow_11_lt_smoothMinus : 2 ^ 11 < smoothMinus := by
  unfold smoothMinus
  norm_num

theorem smoothMinus_lt_two_pow_12 : smoothMinus < 2 ^ 12 := by
  unfold smoothMinus
  norm_num

theorem two_pow_172_lt_smoothPlus : 2 ^ 172 < smoothPlus := by
  unfold smoothPlus
  norm_num

theorem smoothPlus_lt_two_pow_173 : smoothPlus < 2 ^ 173 := by
  unfold smoothPlus
  norm_num

theorem smoothMinus_cubed_lt_p : smoothMinus ^ 3 < p := by
  unfold smoothMinus p
  norm_num

theorem smoothPlus_cubed_gt_p : p < smoothPlus ^ 3 := by
  unfold smoothPlus p
  norm_num

def smoothMinusFull : ℕ := smoothMinus * pMinusFactor

theorem p_sub_one_full_smooth_factorization :
    p - 1 = smoothMinusFull * pMinusLargeFactor := by
  rw [p_sub_one_factorization]
  unfold smoothMinusFull
  ring

theorem two_pow_50_lt_smoothMinusFull : 2 ^ 50 < smoothMinusFull := by
  unfold smoothMinusFull smoothMinus pMinusFactor
  norm_num

theorem smoothMinusFull_lt_two_pow_51 : smoothMinusFull < 2 ^ 51 := by
  unfold smoothMinusFull smoothMinus pMinusFactor
  norm_num

def smoothPlusFull : ℕ := smoothPlus * pPlusFactor

theorem p_add_one_full_smooth_factorization :
    p + 1 = smoothPlusFull * pPlusLargeFactor := by
  rw [p_add_one_factorization]
  unfold smoothPlusFull
  ring

theorem two_pow_196_lt_smoothPlusFull : 2 ^ 196 < smoothPlusFull := by
  unfold smoothPlusFull smoothPlus pPlusFactor
  norm_num

theorem smoothPlusFull_lt_two_pow_197 : smoothPlusFull < 2 ^ 197 := by
  unfold smoothPlusFull smoothPlus pPlusFactor
  norm_num

def HasFrobeniusEigenvalue (p : ℕ) (t : ℤ) (ell : ℕ) : Prop :=
  ∃ lam : ZMod ell, lam ^ 2 - (t : ZMod ell) * lam + (p : ZMod ell) = 0

theorem no_frob_eigenvalue_3 : ¬ HasFrobeniusEigenvalue p trace 3 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem no_frob_eigenvalue_5 : ¬ HasFrobeniusEigenvalue p trace 5 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem no_frob_eigenvalue_7 : ¬ HasFrobeniusEigenvalue p trace 7 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem no_frob_eigenvalue_11 : ¬ HasFrobeniusEigenvalue p trace 11 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem no_frob_eigenvalue_13 : ¬ HasFrobeniusEigenvalue p trace 13 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem twist_no_frob_eigenvalue_3 : ¬ HasFrobeniusEigenvalue p (-trace) 3 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem twist_no_frob_eigenvalue_5 : ¬ HasFrobeniusEigenvalue p (-trace) 5 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem twist_no_frob_eigenvalue_7 : ¬ HasFrobeniusEigenvalue p (-trace) 7 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem twist_no_frob_eigenvalue_11 : ¬ HasFrobeniusEigenvalue p (-trace) 11 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem twist_no_frob_eigenvalue_13 : ¬ HasFrobeniusEigenvalue p (-trace) 13 := by
  unfold HasFrobeniusEigenvalue trace p n
  decide

theorem twist_trace_eq_neg_trace :
    ((p : ℤ) + 1 - (twistOrder : ℤ)) = -trace := by
  unfold trace twistOrder p n
  norm_num

theorem frobeniusDisc_neg : frobeniusDisc < 0 := by
  unfold frobeniusDisc trace p n
  norm_num

theorem trace_sq_lt_four_p : trace ^ 2 < 4 * (p : ℤ) := by
  have h := frobeniusDisc_neg
  unfold frobeniusDisc at h
  linarith

end P384SmoothChecklist
