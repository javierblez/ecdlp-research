import Mathlib

namespace ECDLP
namespace R967

/-- (1) With `N = p + 1 - t`, `N = p - 1` iff `t = 2`. -/
theorem H1 (p t : ℤ) : p + 1 - t = p - 1 ↔ t = 2 := by
  constructor <;> intro h <;> linarith

/-- (2a) If `t = 2` and `r ∣ N`, then `r ∣ p - 1`. -/
theorem H2_dvd (p t r : ℤ) (ht : t = 2) (hr : r ∣ p + 1 - t) :
    r ∣ p - 1 := by
  have h : p + 1 - t = p - 1 := by rw [ht]; ring
  rwa [h] at hr

/-- (2b) For natural parameters in characteristic `r`, `t = 2` and `r ∣ N`
force `p ≡ 1 (mod r)`, so the embedding degree `ord_r(p)` equals 1. -/
theorem H2_order (p t r : ℕ) (hp : 1 ≤ p) (ht : t = 2)
    (hr : r ∣ p + 1 - t) : orderOf (p : ZMod r) = 1 := by
  rw [orderOf_eq_one_iff]
  have hsub : p + 1 - t = p - 1 := by omega
  have hd : r ∣ p - 1 := by rwa [hsub] at hr
  have hcast : ((p : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' hp).mpr hd).symm
  simpa using hcast

/-- (3) If `r` divides both `p - 1` and `p + 1 - t`, and `r > |t - 2|`,
then `t = 2`. -/
theorem H3_large_divisor (p t r : ℤ) (hr1 : r ∣ p - 1)
    (hr2 : r ∣ p + 1 - t) (hbig : |t - 2| < r) : t = 2 := by
  have hdiff : r ∣ t - 2 := by
    have h1 : r ∣ (p + 1 - t) - (p - 1) := dvd_sub hr2 hr1
    have h2 : (p + 1 - t) - (p - 1) = 2 - t := by ring
    rw [h2] at h1
    have h3 : r ∣ -(2 - t) := dvd_neg.mpr h1
    simpa [show -(2 - t : ℤ) = t - 2 by ring] using h3
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg (t - 2)) hbig
  by_contra hne
  obtain ⟨k, hk⟩ := hdiff
  have hk0 : k ≠ 0 := by
    intro hk0
    apply hne
    rw [hk0] at hk
    linarith
  have hk1 : (1 : ℤ) ≤ |k| := by
    have : 0 < |k| := abs_pos.mpr hk0
    omega
  have hge : r ≤ |t - 2| := by
    rw [hk, abs_mul, abs_of_pos hrpos]
    nlinarith [abs_nonneg k]
  omega

/-- (4) If `p` and `r` are odd and `r ∣ p - 1`, then the cofactor
`(p - 1) / r` is even. -/
theorem H4_cofactor_even (p r : ℕ) (hp : Odd p) (hr : Odd r)
    (hd : r ∣ p - 1) : Even ((p - 1) / r) := by
  rw [even_iff_two_dvd]
  rcases hp with ⟨m, hm⟩
  have hp1 : p - 1 = 2 * m := by omega
  have hrpos : 0 < r := by
    rcases hr with ⟨n, hn⟩
    omega
  have hcop : Nat.Coprime r 2 := Nat.coprime_two_right.mpr hr
  have hd2 : r ∣ m * 2 := by
    rw [mul_comm]
    simpa [hp1] using hd
  have hdm : r ∣ m := (hcop.dvd_mul_right).mp hd2
  obtain ⟨q, hq⟩ := hdm
  have hp1' : p - 1 = (2 * q) * r := by
    rw [hp1, hq]
    ring
  have h1 : ((p - 1) / r) * r = p - 1 := Nat.div_mul_cancel hd
  have heq : (p - 1) / r = 2 * q :=
    Nat.mul_right_cancel hrpos (h1.trans hp1')
  exact ⟨q, heq⟩

/-- (4 corollary) A prime-order curve with odd order `r` (so `N = r = p - 1`
when `t = 2`) cannot have trace `t = 2`. -/
theorem H4_no_prime_order_trace2 (p r : ℕ) (hp : Odd p) (hr : Odd r)
    (hprime : Nat.Prime r) (horder : p - 1 = r) : False := by
  have hd : r ∣ p - 1 := by rw [horder]
  have he : Even ((p - 1) / r) := H4_cofactor_even p r hp hr hd
  have hrpos : 0 < r := hprime.pos
  have hq : (p - 1) / r = 1 := by rw [horder]; exact Nat.div_self hrpos
  rw [hq] at he
  exact absurd he (by norm_num)

end R967
end ECDLP
