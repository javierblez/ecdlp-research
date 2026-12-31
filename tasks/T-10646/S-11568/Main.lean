import Mathlib

/-!
# ECDLP.R1015.H2: CM Frobenius norm-equation congruence forcing

For `E_b / F_p : y^2 = x^3 + b` with `j = 0` and `p = 1 (mod 6)`, the
Frobenius trace `t` and the Eisenstein imaginary part `v` satisfy the CM norm
equation `4p = t^2 + 3v^2`.  If `r = p + 1 - t` is prime and `r > 3`, then
`2` and `3` do not divide `r`.  Reducing the norm equation and `r = p + 1 - t`
modulo `2` and modulo `3` forces:

* `t = 1 (mod 6)`,
* `r = 1 (mod 6)`,
* `v = 1 (mod 2)` (so `v` is odd).

We also prove the pseudo-Mersenne offset constraints for `p = 2^k - c`:
`c` is odd, `c = 0 (mod 3)` when `k` is even, and `c = 1 (mod 3)` when `k`
is odd.  Hence the mod-6 offset rule is `c = 3 (mod 6)` for even `k` and
`c = 1 (mod 6)` for odd `k`.  All proofs are kernel-checked with zero unfinished proof holes and only the
standard axioms.
-/

namespace ECDLP.R1015

lemma zmod2_ne_zero_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  have h : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  exact h x hx

lemma zmod2_sq_eq_self (x : ZMod 2) : x ^ 2 = x := by
  have h : ∀ y : ZMod 2, y ^ 2 = y := by decide
  exact h x

lemma six_dvd_of_two_three (n : ℤ) (h2 : (2 : ℤ) ∣ n) (h3 : (3 : ℤ) ∣ n) : (6 : ℤ) ∣ n := by
  omega

lemma two_dvd_of_zmod2_eq_one (x : ℤ) (hx : (x : ZMod 2) = 1) : (2 : ℤ) ∣ x - 1 := by
  have hd : (2 : ℤ) ∣ (1 : ℤ) - x := (ZMod.intCast_eq_intCast_iff_dvd_sub x 1 2).mp hx
  rcases hd with ⟨q, hq⟩
  exact ⟨-q, by omega⟩

lemma three_dvd_of_zmod3_eq_one (x : ℤ) (hx : (x : ZMod 3) = 1) : (3 : ℤ) ∣ x - 1 := by
  have hd : (3 : ℤ) ∣ (1 : ℤ) - x := (ZMod.intCast_eq_intCast_iff_dvd_sub x 1 3).mp hx
  rcases hd with ⟨q, hq⟩
  exact ⟨-q, by omega⟩

lemma zmod6_eq_one_of_two_three (x : ℤ)
    (h2 : (2 : ℤ) ∣ x - 1) (h3 : (3 : ℤ) ∣ x - 1) : (x : ZMod 6) = 1 := by
  have h6 : (6 : ℤ) ∣ x - 1 := six_dvd_of_two_three (x - 1) h2 h3
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub x 1 6).mpr
  rcases h6 with ⟨q, hq⟩
  exact ⟨-q, by omega⟩

lemma intCast_mod2_of_six_dvd (p : ℤ) (hp : (6 : ℤ) ∣ p - 1) : (p : ZMod 2) = 1 := by
  have h2 : (2 : ℤ) ∣ p - 1 := dvd_trans (by norm_num : (2 : ℤ) ∣ 6) hp
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub p 1 2).mpr
  rcases h2 with ⟨q, hq⟩
  exact ⟨-q, by omega⟩

lemma intCast_mod3_of_six_dvd (p : ℤ) (hp : (6 : ℤ) ∣ p - 1) : (p : ZMod 3) = 1 := by
  have h3 : (3 : ℤ) ∣ p - 1 := dvd_trans (by norm_num : (3 : ℤ) ∣ 6) hp
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub p 1 3).mpr
  rcases h3 with ⟨q, hq⟩
  exact ⟨-q, by omega⟩

lemma zmod2_forces (p r t v : ZMod 2)
    (hp : p = 1) (hr : r = p + 1 - t) (hr0 : r ≠ 0)
    (hn : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t = 1 ∧ v = 1 := by
  have h : ∀ p r t v : ZMod 2,
      p = 1 → r = p + 1 - t → r ≠ 0 →
      4 * p = t ^ 2 + 3 * v ^ 2 → t = 1 ∧ v = 1 := by decide
  exact h p r t v hp hr hr0 hn

lemma zmod3_forces (p r t v : ZMod 3)
    (hp : p = 1) (hr : r = p + 1 - t) (hr0 : r ≠ 0)
    (hn : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t = 1 ∧ r = 1 := by
  have h : ∀ p r t v : ZMod 3,
      p = 1 → r = p + 1 - t → r ≠ 0 →
      4 * p = t ^ 2 + 3 * v ^ 2 → t = 1 ∧ r = 1 := by decide
  exact h p r t v hp hr hr0 hn

theorem H2_core (p r t v : ℤ)
    (hp : (6 : ℤ) ∣ p - 1)
    (hnorm : 4 * p = t ^ 2 + 3 * v ^ 2)
    (hr : r = p + 1 - t)
    (hr2 : ¬ (2 : ℤ) ∣ r)
    (hr3 : ¬ (3 : ℤ) ∣ r) :
    ((6 : ℤ) ∣ t - 1) ∧ ((6 : ℤ) ∣ r - 1) ∧ ((2 : ℤ) ∣ v - 1) := by
  have hp2 : (p : ZMod 2) = 1 := intCast_mod2_of_six_dvd p hp
  have hp3 : (p : ZMod 3) = 1 := intCast_mod3_of_six_dvd p hp
  have hr2z : (r : ZMod 2) ≠ 0 := by
    intro hz
    exact hr2 ((ZMod.intCast_zmod_eq_zero_iff_dvd r 2).mp hz)
  have hr3z : (r : ZMod 3) ≠ 0 := by
    intro hz
    exact hr3 ((ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hz)
  have hr_cast2 : (r : ZMod 2) = (p : ZMod 2) + 1 - (t : ZMod 2) := by
    rw [hr]
    push_cast
    ring
  have hr_cast3 : (r : ZMod 3) = (p : ZMod 3) + 1 - (t : ZMod 3) := by
    rw [hr]
    push_cast
    ring
  have hnorm2 : (4 : ZMod 2) * (p : ZMod 2) = (t : ZMod 2) ^ 2 + 3 * (v : ZMod 2) ^ 2 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 2)) hnorm
    push_cast at h
    exact h
  have hnorm3 : (4 : ZMod 3) * (p : ZMod 3) = (t : ZMod 3) ^ 2 + 3 * (v : ZMod 3) ^ 2 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 3)) hnorm
    push_cast at h
    exact h
  have h2 := zmod2_forces (p : ZMod 2) (r : ZMod 2) (t : ZMod 2) (v : ZMod 2)
    hp2 hr_cast2 hr2z hnorm2
  have h3 := zmod3_forces (p : ZMod 3) (r : ZMod 3) (t : ZMod 3) (v : ZMod 3)
    hp3 hr_cast3 hr3z hnorm3
  have ht2 : (t : ZMod 2) = 1 := h2.1
  have hv2 : (v : ZMod 2) = 1 := h2.2
  have ht3 : (t : ZMod 3) = 1 := h3.1
  have hr3one : (r : ZMod 3) = 1 := h3.2
  have hr2one : (r : ZMod 2) = 1 := by
    rw [hr_cast2, hp2, ht2]
    decide
  have ht2d : (2 : ℤ) ∣ t - 1 := two_dvd_of_zmod2_eq_one t ht2
  have ht3d : (3 : ℤ) ∣ t - 1 := three_dvd_of_zmod3_eq_one t ht3
  have ht6d : (6 : ℤ) ∣ t - 1 := six_dvd_of_two_three (t - 1) ht2d ht3d
  have hr2d : (2 : ℤ) ∣ r - 1 := two_dvd_of_zmod2_eq_one r hr2one
  have hr3d : (3 : ℤ) ∣ r - 1 := three_dvd_of_zmod3_eq_one r hr3one
  have hr6d : (6 : ℤ) ∣ r - 1 := six_dvd_of_two_three (r - 1) hr2d hr3d
  have hv2d : (2 : ℤ) ∣ v - 1 := two_dvd_of_zmod2_eq_one v hv2
  exact ⟨ht6d, hr6d, hv2d⟩

theorem H2 (p r : ℕ) (t v : ℤ)
    (hp : (6 : ℤ) ∣ (p : ℤ) - 1)
    (hnorm : 4 * (p : ℤ) = t ^ 2 + 3 * v ^ 2)
    (hr : (r : ℤ) = (p : ℤ) + 1 - t)
    (hprime : Nat.Prime r) (hgt : 3 < r) :
    ((6 : ℤ) ∣ t - 1) ∧ ((6 : ℤ) ∣ (r : ℤ) - 1) ∧ ((2 : ℤ) ∣ v - 1) := by
  have hnot2nat : ¬ (2 : ℕ) ∣ r := by
    intro hd
    have heq : r = 2 := (hprime.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).mp hd
    omega
  have hnot3nat : ¬ (3 : ℕ) ∣ r := by
    intro hd
    have heq : r = 3 := (hprime.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp hd
    omega
  have hnot2z : ¬ (2 : ℤ) ∣ (r : ℤ) := by
    intro hz
    apply hnot2nat
    exact_mod_cast hz
  have hnot3z : ¬ (3 : ℤ) ∣ (r : ℤ) := by
    intro hz
    apply hnot3nat
    exact_mod_cast hz
  exact H2_core (p : ℤ) (r : ℤ) t v hp hnorm hr hnot2z hnot3z

/-- Alias matching the reduction branch main label. -/
theorem main (p r : ℕ) (t v : ℤ)
    (hp : (6 : ℤ) ∣ (p : ℤ) - 1)
    (hnorm : 4 * (p : ℤ) = t ^ 2 + 3 * v ^ 2)
    (hr : (r : ℤ) = (p : ℤ) + 1 - t)
    (hprime : Nat.Prime r) (hgt : 3 < r) :
    ((6 : ℤ) ∣ t - 1) ∧ ((6 : ℤ) ∣ (r : ℤ) - 1) ∧ ((2 : ℤ) ∣ v - 1) :=
  H2 p r t v hp hnorm hr hprime hgt

/-- The same forcing stated in `ZMod` notation: `t = 1` and `r = 1` in
`ZMod 6`, and `v = 1` in `ZMod 2` (i.e. `v` is odd). -/
theorem H2_zmod6 (p r : ℕ) (t v : ℤ)
    (hp : (6 : ℤ) ∣ (p : ℤ) - 1)
    (hnorm : 4 * (p : ℤ) = t ^ 2 + 3 * v ^ 2)
    (hr : (r : ℤ) = (p : ℤ) + 1 - t)
    (hprime : Nat.Prime r) (hgt : 3 < r) :
    (t : ZMod 6) = 1 ∧ (r : ZMod 6) = 1 ∧ (v : ZMod 2) = 1 := by
  obtain ⟨ht6, hr6, hv2⟩ := H2 p r t v hp hnorm hr hprime hgt
  have ht_z : (t : ZMod 6) = 1 := by
    apply zmod6_eq_one_of_two_three t
    · exact dvd_trans (by norm_num : (2 : ℤ) ∣ 6) ht6
    · exact dvd_trans (by norm_num : (3 : ℤ) ∣ 6) ht6
  have hr_z : ((r : ℤ) : ZMod 6) = 1 := by
    apply zmod6_eq_one_of_two_three (r : ℤ)
    · exact dvd_trans (by norm_num : (2 : ℤ) ∣ 6) hr6
    · exact dvd_trans (by norm_num : (3 : ℤ) ∣ 6) hr6
  have hv_z : (v : ZMod 2) = 1 := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub v 1 2).mpr
    rcases hv2 with ⟨q, hq⟩
    exact ⟨-q, by omega⟩
  refine ⟨ht_z, ?_, hv_z⟩
  simpa using hr_z

lemma zmod2_sum_eq_zero (a b : ZMod 2) (ha : a = 1) (hs : a + b = 0) : b = 1 := by
  have h : ∀ a b : ZMod 2, a = 1 → a + b = 0 → b = 1 := by decide
  exact h a b ha hs

lemma zmod3_sum_eq_one (a b : ZMod 3) (ha : a = 1) (hs : a + b = 1) : b = 0 := by
  have h : ∀ a b : ZMod 3, a = 1 → a + b = 1 → b = 0 := by decide
  exact h a b ha hs

lemma zmod3_sum_eq_two (a b : ZMod 3) (ha : a = 1) (hs : a + b = 2) : b = 1 := by
  have h : ∀ a b : ZMod 3, a = 1 → a + b = 2 → b = 1 := by decide
  exact h a b ha hs

theorem offset_congruences (k c p : ℕ)
    (hpc : p = 2 ^ k - c)
    (hgt : 3 < p)
    (hp6 : (6 : ℤ) ∣ (p : ℤ) - 1) :
    ((c : ZMod 2) = 1) ∧
      (∀ m : ℕ, k = 2 * m → (c : ZMod 3) = 0) ∧
      (∀ m : ℕ, k = 2 * m + 1 → (c : ZMod 3) = 1) := by
  have hsum : p + c = 2 ^ k := by omega
  have hk0 : k ≠ 0 := by
    intro hk
    subst k
    norm_num at hsum
    omega
  have hp2 : (p : ZMod 2) = 1 := by
    simpa using intCast_mod2_of_six_dvd (p : ℤ) hp6
  have hp3 : (p : ZMod 3) = 1 := by
    simpa using intCast_mod3_of_six_dvd (p : ℤ) hp6
  have hsum2 : (p : ZMod 2) + (c : ZMod 2) = (2 : ZMod 2) ^ k := by
    have h := congrArg (fun n : ℕ => (n : ZMod 2)) hsum
    push_cast at h
    exact h
  have hsum3 : (p : ZMod 3) + (c : ZMod 3) = (2 : ZMod 3) ^ k := by
    have h := congrArg (fun n : ℕ => (n : ZMod 3)) hsum
    push_cast at h
    exact h
  have hpow2 : (2 : ZMod 2) ^ k = 0 := by
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20]
    exact zero_pow hk0
  have hsum2zero : (p : ZMod 2) + (c : ZMod 2) = 0 := by
    rw [hsum2, hpow2]
  have hc2 : (c : ZMod 2) = 1 := zmod2_sum_eq_zero _ _ hp2 hsum2zero
  refine ⟨hc2, ?_, ?_⟩
  · intro m hm
    have h2m : (2 : ZMod 3) ^ (2 * m) = 1 := by
      rw [pow_mul]
      have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
      rw [h4, one_pow]
    have hsum3m : (p : ZMod 3) + (c : ZMod 3) = 1 := by
      rw [hsum3, hm, h2m]
    exact zmod3_sum_eq_one _ _ hp3 hsum3m
  · intro m hm
    have h2m : (2 : ZMod 3) ^ (2 * m) = 1 := by
      rw [pow_mul]
      have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
      rw [h4, one_pow]
    have h2modd : (2 : ZMod 3) ^ (2 * m + 1) = 2 := by
      rw [pow_succ, h2m]
      norm_num
    have hsum3m : (p : ZMod 3) + (c : ZMod 3) = 2 := by
      rw [hsum3, hm, h2modd]
    exact zmod3_sum_eq_two _ _ hp3 hsum3m

end ECDLP.R1015
