import Mathlib

namespace ECDLP.R350J0

/-- The difference of m-th powers of `r + s` and `s` is divisible by `r`,
for every integer `r`, `s` and natural number `m` (no coprimality needed). -/
theorem pow_sub_dvd (r s : ℤ) (m : ℕ) :
    r ∣ (r + s) ^ m - s ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨s ^ n + (r + s) * k, ?_⟩
      have hk' : (r + s) ^ n = s ^ n + r * k := by linarith
      rw [pow_succ, pow_succ, hk']
      ring

/-- General congruence-transfer theorem (no coprimality assumption):
if `p = r + s` in `ℤ`, then `r ∣ p^m - 1 ↔ r ∣ s^m - 1` for every `m`. -/
theorem H3_general (r p s : ℤ) (hp : p = r + s) (m : ℕ) :
    r ∣ p ^ m - 1 ↔ r ∣ s ^ m - 1 := by
  subst hp
  have hd : r ∣ (r + s) ^ m - s ^ m := pow_sub_dvd r s m
  constructor
  · intro h
    have hsub : r ∣ ((r + s) ^ m - 1) - ((r + s) ^ m - s ^ m) := dvd_sub h hd
    have heq : ((r + s) ^ m - 1) - ((r + s) ^ m - s ^ m) = s ^ m - 1 := by ring
    rwa [heq] at hsub
  · intro h
    have hadd : r ∣ ((r + s) ^ m - s ^ m) + (s ^ m - 1) := dvd_add hd h
    have heq : ((r + s) ^ m - s ^ m) + (s ^ m - 1) = (r + s) ^ m - 1 := by ring
    rwa [heq] at hadd

/-- Positive-integer version with stated coprimality `gcd(r,s)=1`.
If `p = r + s` then `r ∣ p^m - 1 ↔ r ∣ s^m - 1` for every `m ≥ 1`. -/
theorem H3_nat (r p s m : ℕ) (hr : 0 < r) (hs : 0 < s) (hp : p = r + s)
    (hcop : Nat.Coprime r s) (hm : 1 ≤ m) :
    r ∣ p ^ m - 1 ↔ r ∣ s ^ m - 1 := by
  have hp_pos : 0 < p := by omega
  have hp1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hs1 : 1 ≤ s ^ m := Nat.one_le_pow m s (by omega)
  have hp_int : (p : ℤ) = (r : ℤ) + (s : ℤ) := by exact_mod_cast hp
  have hI := H3_general (r : ℤ) (p : ℤ) (s : ℤ) hp_int m
  have hP : (((p ^ m - 1 : ℕ) : ℤ) = (p : ℤ) ^ m - 1) := by
    rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
  have hS : (((s ^ m - 1 : ℕ) : ℤ) = (s : ℤ) ^ m - 1) := by
    rw [Nat.cast_sub hs1, Nat.cast_pow, Nat.cast_one]
  rw [← hP, ← hS] at hI
  exact_mod_cast hI

/-- Multiplicative-order transfer in `ZMod r`:
if `p = r + s` then the multiplicative orders of `p` and `s` modulo `r`
are equal (with `gcd(r,s)=1` ensuring both are units). -/
theorem order_transfer (r p s : ℕ) (hp : p = r + s) :
    orderOf (p : ZMod r) = orderOf (s : ZMod r) := by
  have hcast : (p : ZMod r) = (s : ZMod r) := by
    rw [hp, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [hcast]

/-- Under coprimality the residues `p` and `s` are units of `ZMod r`. -/
theorem isUnit_residues (r p s : ℕ) (hp : p = r + s) (hcop : Nat.Coprime r s) :
    IsUnit (p : ZMod r) ∧ IsUnit (s : ZMod r) := by
  have hsp : Nat.Coprime s r := Nat.coprime_comm.mp hcop
  have hs_unit : IsUnit (s : ZMod r) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hsp
  have hcast : (p : ZMod r) = (s : ZMod r) := by
    rw [hp, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [hcast]
  exact ⟨hs_unit, hs_unit⟩

/-- Coprime order-transfer corollary: both residues are units of `ZMod r` and
the multiplicative orders `ord_r(p)` and `ord_r(s)` coincide. -/
theorem order_transfer_coprime (r p s : ℕ) (hp : p = r + s)
    (hcop : Nat.Coprime r s) :
    IsUnit (p : ZMod r) ∧ IsUnit (s : ZMod r) ∧
      orderOf (p : ZMod r) = orderOf (s : ZMod r) := by
  have hu := isUnit_residues r p s hp hcop
  exact ⟨hu.1, hu.2, order_transfer r p s hp⟩

/-- Main packaged statement `ECDLP.R350J0.H3`: with `p = r + s`, `gcd(r,s)=1`
and `m ≥ 1`, divisibility of `p^m - 1` by `r` is equivalent to divisibility of
`s^m - 1` by `r`. -/
theorem H3 (r p s m : ℕ) (hr : 0 < r) (hs : 0 < s) (hp : p = r + s)
    (hcop : Nat.Coprime r s) (hm : 1 ≤ m) :
    r ∣ p ^ m - 1 ↔ r ∣ s ^ m - 1 :=
  H3_nat r p s m hr hs hp hcop hm

end ECDLP.R350J0
