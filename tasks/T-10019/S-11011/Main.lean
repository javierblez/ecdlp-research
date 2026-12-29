import Mathlib

/-!
# Zero hom from `ZMod r` to `ZMod N` when `(r, N) = 1`

Core group-theoretic input for the quadratic-twist DLP independence theorem:
if `r` is prime and `r ∤ N`, then the additive group `ZMod N` has no element
of order `r`; hence every additive hom `ZMod r →+ ZMod N` is zero.
This is the Lean formalization of `Hom(E(F_p), E'(F_p)) = {0}` in the
non-boundary case `r ∤ #E'(F_p)`.
-/

namespace ECDLP

theorem add_monoid_hom_eq_zero_of_coprime {r N : ℕ} (hr : Nat.Prime r)
    (hcop : Nat.Coprime r N) (f : ZMod r →+ ZMod N) : f = 0 := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hNne : N ≠ 0 := by
    intro hN
    subst hN
    have hr1 : r = 1 := by simpa using hcop
    exact hr.ne_one hr1
  haveI : NeZero N := ⟨hNne⟩
  ext x
  have h1 : f 1 = 0 := by
    have hr0 : r • (1 : ZMod r) = 0 := by simp
    have hrmul : r • f 1 = 0 := by
      calc
        r • f 1 = f (r • 1) := by rw [map_nsmul]
        _ = f 0 := by rw [hr0]
        _ = 0 := by rw [map_zero]
    have hr_mul : (r : ZMod N) * f 1 = 0 := by
      rwa [nsmul_eq_mul] at hrmul
    have hval : ((r : ZMod N) * f 1).val = 0 := by simpa using hr_mul
    rw [ZMod.val_mul] at hval
    have hrval : (r : ZMod N).val = r % N := by simp
    rw [hrval] at hval
    have hNdvd : N ∣ (r % N) * (f 1).val := Nat.dvd_of_mod_eq_zero hval
    have hcop' : Nat.Coprime (r % N) N := by
      simpa using hcop
    have hNv : N ∣ (f 1).val :=
      Nat.Coprime.dvd_of_dvd_mul_left hcop'.symm hNdvd
    have hlt : (f 1).val < N := ZMod.val_lt (f 1)
    have hval0 : (f 1).val = 0 := Nat.eq_zero_of_dvd_of_lt hNv hlt
    have hcast : f 1 = ((f 1).val : ZMod N) :=
      (ZMod.natCast_zmod_val (f 1)).symm
    rw [hcast, hval0]
    simp
  have hx : f x = (x.val : ℕ) • f 1 := by
    have hx1 : x = (x.val : ℕ) • (1 : ZMod r) := by
      rw [nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_zmod_val x).symm
    calc
      f x = f ((x.val : ℕ) • (1 : ZMod r)) := by
        conv_lhs => rw [hx1]
      _ = (x.val : ℕ) • f 1 := by rw [map_nsmul]
  rw [hx, h1]
  exact nsmul_zero x.val

end ECDLP