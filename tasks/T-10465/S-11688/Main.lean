import Mathlib

namespace ECDLP.R1008

/-- `4` is nonzero in `ZMod r` for prime `r > 3`. -/
theorem four_ne_zero (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r) :
    (4 : ZMod r) ≠ 0 := by
  change ((4 : ℕ) : ZMod r) ≠ 0
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have h4 : r ≤ 4 := Nat.le_of_dvd (by norm_num) h
  have hprime : Nat.Prime r := Fact.out
  have hr_eq : r = 4 := by omega
  subst r
  norm_num at hprime

/-- `2` is nonzero in `ZMod r` for prime `r > 3`. -/
theorem two_ne_zero (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r) :
    (2 : ZMod r) ≠ 0 := by
  change ((2 : ℕ) : ZMod r) ≠ 0
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have h2 : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
  have hprime : Nat.Prime r := Fact.out
  have hr_eq : r = 2 := by omega
  subst r
  have : 3 < 2 := hr3
  omega

/-- `3` is nonzero in `ZMod r` for prime `r > 3`. -/
theorem three_ne_zero (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r) :
    (3 : ZMod r) ≠ 0 := by
  change ((3 : ℕ) : ZMod r) ≠ 0
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have h3 : r ≤ 3 := Nat.le_of_dvd (by norm_num) h
  exact Nat.not_le.mpr hr3 h3

/-- The discriminant identity `(2*lam + 1)^2 + 3 = 4*(lam^2 + lam + 1)`. -/
theorem discr_identity (r : ℕ) (lam : ZMod r) :
    (2 * lam + 1) ^ 2 + 3 = 4 * (lam ^ 2 + lam + 1) := by
  ring

/-- A root of `X^2 + X + 1` maps to the square root `2*lam + 1` of `-3`. -/
theorem root_to_sqrt (r : ℕ) [Fact (Nat.Prime r)] (_hr3 : 3 < r)
    {lam : ZMod r} (h : lam ^ 2 + lam + 1 = 0) :
    (2 * lam + 1) ^ 2 + 3 = 0 := by
  have hid := discr_identity r lam
  rw [h] at hid
  simpa using hid

/-- A square root `x` of `-3` maps to the root `(x - 1)/2` of `X^2 + X + 1`. -/
theorem sqrt_to_root (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r)
    {x : ZMod r} (hx : x ^ 2 + 3 = 0) :
    ((x - 1) / 2) ^ 2 + (x - 1) / 2 + 1 = 0 := by
  let lam : ZMod r := (x - 1) / 2
  change lam ^ 2 + lam + 1 = 0
  have h2ne : (2 : ZMod r) ≠ 0 := two_ne_zero r hr3
  have h2 : (2 : ZMod r) * lam = x - 1 := by
    dsimp [lam]
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (2 : ZMod r) (x - 1),
      mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
  have h2lam : 2 * lam + 1 = x := by
    rw [h2]
    ring
  have hleft : (2 * lam + 1) ^ 2 + 3 = 0 := by
    rw [h2lam]
    exact hx
  have hfac : 4 * (lam ^ 2 + lam + 1) = 0 := by
    rw [← discr_identity r lam]
    exact hleft
  exact (mul_eq_zero.mp hfac).resolve_left (four_ne_zero r hr3)

/-- Explicit bijection between roots of `X^2 + X + 1` and roots of `X^2 + 3`. -/
theorem root_iff_sqrt (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r) :
    (∃ lam : ZMod r, lam ^ 2 + lam + 1 = 0) ↔
      (∃ x : ZMod r, x ^ 2 + 3 = 0) := by
  constructor
  · rintro ⟨lam, hlam⟩
    exact ⟨2 * lam + 1, root_to_sqrt r hr3 hlam⟩
  · rintro ⟨x, hx⟩
    exact ⟨(x - 1) / 2, sqrt_to_root r hr3 hx⟩

/-- A root of `X^2 + X + 1` satisfies `lam^3 = 1`. -/
theorem root_cube_eq_one (r : ℕ) [Fact (Nat.Prime r)] (_hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 := by
  have hfac : (lam - 1) * (lam ^ 2 + lam + 1) = lam ^ 3 - 1 := by
    ring
  have h0 : lam ^ 3 - 1 = 0 := by
    rw [← hfac, hlam, mul_zero]
  exact sub_eq_zero.mp h0

/-- A root of `X^2 + X + 1` is not `1`. -/
theorem root_ne_one (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ≠ 1 := by
  intro h1
  rw [h1] at hlam
  norm_num at hlam
  have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp hlam
  have hle : r ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  exact Nat.not_le.mpr hr3 hle

/-- Any root of `X^2 + X + 1` has multiplicative order exactly `3`. -/
theorem root_orderOf_eq_three (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    orderOf lam = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (root_cube_eq_one r hr3 hlam) (root_ne_one r hr3 hlam)

/-- A root of `X^2 + X + 1` forces `3 ∣ r - 1`. -/
theorem root_three_dvd (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    3 ∣ r - 1 := by
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0] at hlam
    norm_num at hlam
  have hdvd : orderOf lam ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hlam0
  rw [root_orderOf_eq_three r hr3 hlam] at hdvd
  exact hdvd

/-- Any two roots are equal or are the pair `lam, -1 - lam`. -/
theorem root_eq_or_neg_one_sub (r : ℕ) [Fact (Nat.Prime r)]
    {lam mu : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0)
    (hmu : mu ^ 2 + mu + 1 = 0) :
    mu = lam ∨ mu = -1 - lam := by
  have hfac : (mu - lam) * (mu + lam + 1) =
      (mu ^ 2 + mu + 1) - (lam ^ 2 + lam + 1) := by
    ring
  have h0 : (mu - lam) * (mu + lam + 1) = 0 := by
    rw [hfac, hmu, hlam]
    ring
  rcases mul_eq_zero.mp h0 with h | h
  · left
    exact sub_eq_zero.mp h
  · right
    linear_combination h

/-- If `lam` is a root then `-1 - lam` is also a root. -/
theorem neg_one_sub_root (r : ℕ) [Fact (Nat.Prime r)]
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    (-1 - lam) ^ 2 + (-1 - lam) + 1 = 0 := by
  have h : (-1 - lam) ^ 2 + (-1 - lam) + 1 = lam ^ 2 + lam + 1 := by
    ring
  rw [h, hlam]

/-- The two roots `lam` and `-1 - lam` are distinct for `r > 3`. -/
theorem root_ne_neg_one_sub (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ≠ -1 - lam := by
  intro heq
  have h2 : 2 * lam + 1 = 0 := by
    linear_combination heq
  have hsq : (2 * lam + 1) ^ 2 = 0 := by
    rw [h2, zero_pow (by norm_num : 2 ≠ 0)]
  have hroot := root_to_sqrt r hr3 hlam
  rw [hsq, zero_add] at hroot
  exact three_ne_zero r hr3 hroot

/-- The root set of `X^2 + X + 1` is exactly `{lam, -1 - lam}`. -/
theorem roots_finset_eq_pair (r : ℕ) [Fact (Nat.Prime r)] (_hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    (Finset.univ.filter (fun x : ZMod r => x ^ 2 + x + 1 = 0)) =
      ({lam, -1 - lam} : Finset (ZMod r)) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hx
    rcases root_eq_or_neg_one_sub r hlam hx with rfl | hx2
    · exact Or.inl rfl
    · exact Or.inr hx2
  · rintro (rfl | rfl)
    · exact hlam
    · exact neg_one_sub_root r hlam

/-- Whenever a root exists there are exactly two roots. -/
theorem roots_finset_card_two (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r)
    {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    (Finset.univ.filter (fun x : ZMod r => x ^ 2 + x + 1 = 0)).card = 2 := by
  classical
  rw [roots_finset_eq_pair r hr3 hlam]
  rw [Finset.card_pair (root_ne_neg_one_sub r hr3 hlam)]

/-- The polynomial `X^2 + X + 1` has at most two roots in `ZMod r`. -/
theorem roots_finset_card_le_two (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r) :
    (Finset.univ.filter (fun x : ZMod r => x ^ 2 + x + 1 = 0)).card ≤ 2 := by
  classical
  by_cases h : ∃ lam : ZMod r, lam ^ 2 + lam + 1 = 0
  · obtain ⟨lam, hlam⟩ := h
    rw [roots_finset_card_two r hr3 hlam]
  · have hempty :
        (Finset.univ.filter (fun x : ZMod r => x ^ 2 + x + 1 = 0)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hx
      exact h ⟨x, hx⟩
    rw [hempty]
    simp

/-- From `lam^3 = 1` and `lam != 1` one gets a root of `X^2 + X + 1`. -/
theorem root_of_cube_one_ne_one (r : ℕ) [Fact (Nat.Prime r)]
    {lam : ZMod r} (hcube : lam ^ 3 = 1) (hne : lam ≠ 1) :
    lam ^ 2 + lam + 1 = 0 := by
  have hfac : (lam - 1) * (lam ^ 2 + lam + 1) = 0 := by
    have h : (lam - 1) * (lam ^ 2 + lam + 1) = lam ^ 3 - 1 := by
      ring
    rw [h, hcube, sub_self]
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

/-- When `3 ∣ r - 1`, cyclicity of `(ZMod r)^*` supplies a root of
`X^2 + X + 1`. -/
theorem exists_root_of_three_dvd (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r)
    (h3dvd : 3 ∣ r - 1) :
    ∃ lam : ZMod r, lam ^ 2 + lam + 1 = 0 := by
  classical
  have : IsCyclic (ZMod r)ˣ := ZMod.isCyclic_units_prime Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod r)ˣ)
  have hgcard : orderOf g = r - 1 := by
    rw [hg, Nat.card_eq_fintype_card, ZMod.card_units r]
  let n : ℕ := (r - 1) / 3
  have h3le : 3 ≤ r - 1 := by omega
  have hnpos : 0 < n := Nat.div_pos h3le (by norm_num)
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp hnpos
  have hndvd : n ∣ orderOf g := by
    rw [hgcard]
    exact ⟨3, by simpa [n] using (Nat.div_mul_cancel h3dvd).symm⟩
  have horder_u : orderOf (g ^ n) = 3 := by
    have h := orderOf_pow_of_dvd (x := g) hn hndvd
    rw [hgcard] at h
    rw [h]
    have hmul : 3 * n = r - 1 := by
      dsimp [n]
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel h3dvd
    calc
      (r - 1) / n = (3 * n) / n := by rw [hmul]
      _ = 3 := Nat.mul_div_left 3 hnpos
  let u : (ZMod r)ˣ := g ^ n
  have huorder : orderOf u = 3 := horder_u
  have hu3 : u ^ 3 = 1 := by
    rw [← huorder]
    exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by
    intro hu
    have : orderOf u = 1 := by rw [hu, orderOf_one]
    rw [huorder] at this
    norm_num at this
  let lam : ZMod r := (u : ZMod r)
  have hlamcube : lam ^ 3 = 1 := by
    dsimp [lam]
    have hval : ((u ^ 3 : (ZMod r)ˣ) : ZMod r) = 1 := by rw [hu3]; rfl
    simpa using hval
  have hlamne : lam ≠ 1 := by
    intro hlam1
    apply hu1
    apply Units.ext
    exact hlam1
  exact ⟨lam, root_of_cube_one_ne_one r hlamcube hlamne⟩

/-- Existence of a root of `X^2 + X + 1` is equivalent to `3 ∣ r - 1`. -/
theorem exists_root_iff_three_dvd (r : ℕ) [Fact (Nat.Prime r)] (hr3 : 3 < r) :
    (∃ lam : ZMod r, lam ^ 2 + lam + 1 = 0) ↔ 3 ∣ r - 1 := by
  constructor
  · rintro ⟨lam, hlam⟩
    exact root_three_dvd r hr3 hlam
  · intro h3dvd
    exact exists_root_of_three_dvd r hr3 h3dvd

/-- Existence of a square root of `-3` is equivalent to `3 ∣ r - 1`. -/
theorem exists_sqrt_neg_three_iff_three_dvd (r : ℕ) [Fact (Nat.Prime r)]
    (hr3 : 3 < r) :
    (∃ x : ZMod r, x ^ 2 + 3 = 0) ↔ 3 ∣ r - 1 := by
  rw [← root_iff_sqrt r hr3]
  exact exists_root_iff_three_dvd r hr3

/-- When `3 ∣ r - 1`, an explicit square root of `-3` exists. -/
theorem exists_sqrt_neg_three_of_three_dvd (r : ℕ) [Fact (Nat.Prime r)]
    (hr3 : 3 < r) (h3dvd : 3 ∣ r - 1) :
    ∃ x : ZMod r, x ^ 2 + 3 = 0 :=
  (exists_sqrt_neg_three_iff_three_dvd r hr3).mpr h3dvd

/-- Concrete evaluation at `r = 7`: roots are `2, 4` and square roots of `-3`
are `2, 5`. -/
theorem check_mod_7 :
    (∀ x : ZMod 7, x ^ 2 + x + 1 = 0 ↔ x = 2 ∨ x = 4) ∧
    (∀ x : ZMod 7, x ^ 2 + 3 = 0 ↔ x = 2 ∨ x = 5) := by
  decide

/-- Concrete evaluation at `r = 13`: roots are `3, 9` and square roots of
`-3` are `7, 6`. -/
theorem check_mod_13 :
    (∀ x : ZMod 13, x ^ 2 + x + 1 = 0 ↔ x = 3 ∨ x = 9) ∧
    (∀ x : ZMod 13, x ^ 2 + 3 = 0 ↔ x = 7 ∨ x = 6) := by
  decide

end ECDLP.R1008
