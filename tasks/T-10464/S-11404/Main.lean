import Mathlib

/-!
# Prime-order CM trace parity and mod-3 congruence corollaries

For integers `p, t, c, r` with `p > 3` prime, `p ≡ 1 (mod 3)`,
`4 p = t^2 + 3 c^2`, and `r = p + 1 - t` prime with `r > 3`, we prove:

* `t` and `c` are both odd;
* `t ≡ 1 (mod 3)`;
* `r ≡ 1 (mod 6)`.

Only standard Lean 4 / Mathlib axioms are used; there is no `sorry`.
-/

namespace ECDLP.R1105

/-- A prime integer greater than `3` has odd `toNat`. -/
lemma int_prime_gt_three_natPrime_toNat (n : ℤ) (hgt : 3 < n) (hp : Prime n) :
    Nat.Prime n.toNat := by
  have hpos : 0 < n := by omega
  have h := (Int.prime_iff_natAbs_prime (k := n)).mp hp
  have hnabs_cast : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (le_of_lt hpos)
  have htoNat_cast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hpos)
  have hnabs : n.natAbs = n.toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [hnabs_cast, htoNat_cast]
  simpa [hnabs] using h

/-- A prime integer greater than `3` is odd, i.e. `n % 2 = 1`. -/
lemma int_prime_gt_three_emod_two (n : ℤ) (hgt : 3 < n) (hp : Prime n) :
    n % 2 = 1 := by
  have hpos : 0 < n := by omega
  have hnatPrime : Nat.Prime n.toNat :=
    int_prime_gt_three_natPrime_toNat n hgt hp
  have hneq2 : n.toNat ≠ 2 := by
    intro h2
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hpos)
    have hn2 : n = 2 := by
      rw [← hcast, h2]
      norm_num
    omega
  have hoddNat : Odd n.toNat := Nat.Prime.odd_of_ne_two hnatPrime hneq2
  have hoddInt : Odd n := by
    obtain ⟨k, hk⟩ := hoddNat
    refine ⟨(k : ℤ), ?_⟩
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hpos)
    have hkz := congrArg (fun x : ℕ => (x : ℤ)) hk
    push_cast at hkz
    omega
  exact Int.odd_iff.mp hoddInt

/-- A prime integer greater than `3` is not divisible by `3`. -/
lemma int_prime_gt_three_not_three_dvd (n : ℤ) (hgt : 3 < n) (hp : Prime n) :
    ¬ (3 : ℤ) ∣ n := by
  intro hdvd
  have hpos : 0 < n := by omega
  have hnatPrime : Nat.Prime n.toNat :=
    int_prime_gt_three_natPrime_toNat n hgt hp
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 0 < q := by omega
  have hnat_eq : n.toNat = 3 * q.toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_ofNat,
      Int.toNat_of_nonneg (le_of_lt hpos),
      Int.toNat_of_nonneg (le_of_lt hqpos)]
    exact hq
  have h3dvdNat : 3 ∣ n.toNat := ⟨q.toNat, hnat_eq⟩
  have hne1 : (3 : ℕ) ≠ 1 := by norm_num
  have heq3 : n.toNat = 3 := (Nat.Prime.dvd_iff_eq hnatPrime hne1).mp h3dvdNat
  have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hpos)
  omega

/-- Integral congruence `x % m = 1` yields `(x : ZMod m) = 1`. -/
lemma zmod_eq_one_of_emod (x : ℤ) (m : ℕ) (hm : 1 < m)
    (h : x % (m : ℤ) = 1) : (x : ZMod m) = 1 := by
  have hm1 : (1 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h1emod : (1 : ℤ) % (m : ℤ) = 1 :=
    Int.emod_eq_of_lt (by norm_num) hm1
  have heq : x % (m : ℤ) = 1 % (m : ℤ) := by rw [h1emod, h]
  have hsub : (x - 1) % (m : ℤ) = 0 :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp heq
  have hdvd : (m : ℤ) ∣ x - 1 := (Int.dvd_iff_emod_eq_zero).mpr hsub
  have hdvd' : (m : ℤ) ∣ 1 - x := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    linear_combination -hq
  have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub x (1 : ℤ) m).mpr hdvd'
  simpa using hcast

/-- ZMod congruence `(x : ZMod m) = 1` yields `x % m = 1`. -/
lemma emod_eq_one_of_zmod_eq_one (x : ℤ) (m : ℕ) (hm : 1 < m)
    (h : (x : ZMod m) = 1) : x % (m : ℤ) = 1 := by
  have hcast : (x : ZMod m) = ((1 : ℤ) : ZMod m) := by simpa using h
  have hdvd : (m : ℤ) ∣ (1 : ℤ) - x :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub x (1 : ℤ) m).mp hcast
  have hdvd' : (m : ℤ) ∣ x - 1 := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    linear_combination -hq
  have hsub : (x - 1) % (m : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd'
  have h1emod : (1 : ℤ) % (m : ℤ) = 1 := by
    rw [Int.emod_eq_of_lt] <;> [norm_num; exact_mod_cast hm]
  have heq : x % (m : ℤ) = 1 % (m : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact hsub
  simpa [h1emod] using heq

/-- `x % m = 1` yields `m ∣ x - 1`. -/
lemma dvd_sub_one_of_emod_eq_one (x : ℤ) (m : ℕ) (hm : 1 < m)
    (h : x % (m : ℤ) = 1) : (m : ℤ) ∣ x - 1 := by
  have hm1 : (1 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h1emod : (1 : ℤ) % (m : ℤ) = 1 :=
    Int.emod_eq_of_lt (by norm_num) hm1
  have heq : x % (m : ℤ) = 1 % (m : ℤ) := by rw [h1emod, h]
  have hsub : (x - 1) % (m : ℤ) = 0 :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp heq
  exact (Int.dvd_iff_emod_eq_zero).mpr hsub

/-- In `ZMod 3`, every square is `0` or `1`. -/
lemma zmod3_sq (a : ZMod 3) : a ^ 2 = 0 ∨ a ^ 2 = 1 := by
  fin_cases a <;> decide

/-- In `ZMod 3`, the only solutions of `a^2 = 1` are `1` and `2`. -/
lemma zmod3_sq_eq_one_cases (a : ZMod 3) (h : a ^ 2 = 1) :
    a = 1 ∨ a = 2 := by
  fin_cases a
  · have h0 : (0 : ZMod 3) ^ 2 ≠ 1 := by decide
    exact absurd h h0
  · left; rfl
  · right; rfl

/-- In `ZMod 2`, the only solution of `a^2 = 1` is `1`. -/
lemma zmod2_eq_one_of_sq_eq_one (a : ZMod 2) (h : a ^ 2 = 1) :
    a = 1 := by
  fin_cases a
  · have h0 : (0 : ZMod 2) ^ 2 ≠ 1 := by decide
    exact absurd h h0
  · rfl

/-- Main theorem: prime-order CM norm arithmetic congruences. -/
theorem prime_order_cm_congruences (p t c r : ℤ)
    (hp3 : 3 < p) (hp_prime : Prime p) (hp_mod3 : p % 3 = 1)
    (hnorm : 4 * p = t ^ 2 + 3 * c ^ 2)
    (hr : r = p + 1 - t)
    (hr3 : 3 < r) (hr_prime : Prime r) :
    Odd t ∧ Odd c ∧ t % 3 = 1 ∧ r % 6 = 1 := by
  -- p and r are odd.
  have hp2 : p % 2 = 1 := int_prime_gt_three_emod_two p hp3 hp_prime
  have hr2 : r % 2 = 1 := int_prime_gt_three_emod_two r hr3 hr_prime
  have hpOdd : Odd p := Int.odd_iff.mpr hp2
  have hrOdd : Odd r := Int.odd_iff.mpr hr2

  -- t is odd from r = p + 1 - t and oddness of p, r.
  have ht_eq : t = p + 1 - r := by omega
  have htOdd : Odd t := by
    rw [ht_eq]
    obtain ⟨a, ha⟩ := hpOdd
    obtain ⟨b, hb⟩ := hrOdd
    refine ⟨a - b, ?_⟩
    rw [ha, hb]
    ring
  have ht2 : t % 2 = 1 := Int.odd_iff.mp htOdd

  -- Cast the norm identity to ZMod 2.
  have hnorm2 : (t : ZMod 2) ^ 2 + (c : ZMod 2) ^ 2 = 0 := by
    have hcast : ((4 * p : ℤ) : ZMod 2) =
        ((t ^ 2 + 3 * c ^ 2 : ℤ) : ZMod 2) := by rw [hnorm]
    push_cast at hcast
    have h4 : (4 : ZMod 2) = 0 := by decide
    have h3 : (3 : ZMod 2) = 1 := by decide
    rw [h4, h3] at hcast
    simpa using hcast.symm

  -- t odd and norm mod 2 force c^2 = 1 in ZMod 2.
  have ht_zmod2 : (t : ZMod 2) = 1 :=
    zmod_eq_one_of_emod t 2 (by norm_num) ht2
  have hc_sq : (c : ZMod 2) ^ 2 = 1 := by
    have hsum : (1 : ZMod 2) + (c : ZMod 2) ^ 2 = 0 := by
      simpa [ht_zmod2] using hnorm2
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    linear_combination hsum - h2
  have hc_zmod2 : (c : ZMod 2) = 1 :=
    zmod2_eq_one_of_sq_eq_one (c : ZMod 2) hc_sq
  have hc2 : c % 2 = 1 :=
    emod_eq_one_of_zmod_eq_one c 2 (by norm_num) hc_zmod2
  have hcOdd : Odd c := Int.odd_iff.mpr hc2

  -- Cast the norm identity to ZMod 3 using p = 1 mod 3.
  have hp_zmod3 : (p : ZMod 3) = 1 :=
    zmod_eq_one_of_emod p 3 (by norm_num) hp_mod3
  have hnorm3 : (t : ZMod 3) ^ 2 = 1 := by
    have hcast : ((4 * p : ℤ) : ZMod 3) =
        ((t ^ 2 + 3 * c ^ 2 : ℤ) : ZMod 3) := by rw [hnorm]
    push_cast at hcast
    have h4 : (4 : ZMod 3) = 1 := by decide
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h4, h3, hp_zmod3] at hcast
    simpa using hcast.symm

  -- t is 1 or 2 mod 3; the case 2 | ... would make 3 divide prime r > 3.
  have ht_zmod3 : (t : ZMod 3) = 1 := by
    rcases zmod3_sq_eq_one_cases (t : ZMod 3) hnorm3 with ht1 | ht2
    · exact ht1
    · exfalso
      have hr_cast : (r : ZMod 3) = (p : ZMod 3) + 1 - (t : ZMod 3) := by
        have hcast := congrArg (fun x : ℤ => (x : ZMod 3)) hr
        push_cast at hcast
        exact hcast
      have hr_zero : (r : ZMod 3) = 0 := by
        rw [hr_cast, hp_zmod3, ht2]
        decide
      have h3dvd : (3 : ℤ) ∣ r :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hr_zero
      exact int_prime_gt_three_not_three_dvd r hr3 hr_prime h3dvd
  have ht_mod3 : t % 3 = 1 :=
    emod_eq_one_of_zmod_eq_one t 3 (by norm_num) ht_zmod3

  -- r = p + 1 - t is congruent to 1 mod 3.
  have hr_cast : (r : ZMod 3) = (p : ZMod 3) + 1 - (t : ZMod 3) := by
    have hcast := congrArg (fun x : ℤ => (x : ZMod 3)) hr
    push_cast at hcast
    exact hcast
  have hr_zmod3 : (r : ZMod 3) = 1 := by
    rw [hr_cast, hp_zmod3, ht_zmod3]
    decide
  have hr_mod3 : r % 3 = 1 :=
    emod_eq_one_of_zmod_eq_one r 3 (by norm_num) hr_zmod3

  -- Combine r odd with r = 1 mod 3 to get r = 1 mod 6.
  have hr_not_dvd2 : ¬ (2 : ℤ) ∣ r := by
    intro hd
    have h0 : r % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    omega
  have hr_sub_one_2 : (2 : ℤ) ∣ r - 1 := by omega
  have hr_sub_one_3 : (3 : ℤ) ∣ r - 1 :=
    dvd_sub_one_of_emod_eq_one r 3 (by norm_num) hr_mod3
  have hr_sub_one_6 : (6 : ℤ) ∣ r - 1 := by omega
  have hr_mod6 : r % 6 = 1 := by
    have h1 : (1 : ℤ) % 6 = 1 := by norm_num
    have heq : r % 6 = 1 % 6 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact Int.emod_eq_zero_of_dvd hr_sub_one_6
    simpa [h1] using heq

  exact ⟨htOdd, hcOdd, ht_mod3, hr_mod6⟩

end ECDLP.R1105
