import Mathlib.Tactic

/-!
# T-8898 (`ECDLP.R416J0.H3`): KSS18 mod-21 integrality and prime filtering

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R416J0`.

For `r343(u) = u^6 + 37u^3 + 343`, `t7(u) = u^4 + 16u + 7`, and
`p21(u) = u^8 + 5u^7 + 7u^6 + 37u^5 + 188u^4 + 259u^3 + 343u^2 + 1763u +
2401` over `Int`:
1. `343 | r343(u) <-> 7 | u` and `7 | t7(u) <-> 7 | u`;
2. for `u = 7k`, `21 | p21(7k) <-> k % 3 = 1 \/ k % 3 = 2`
   (equivalently `(7k) % 21 = 7 \/ (7k) % 21 = 14`);
3. at `u = 21m + 7`, both `3 | p21(u)/21` and `3 | r343(u)/343`;
4. at `u = 21m + 14`, `(p21(u)/21) % 3 = 1`, `(r343(u)/343) % 3 = 1`,
   and `3 | (u^2 + 5u + 7)`;
5. packaged target theorem `ECDLP.R416J0.H3`.
-/

namespace ECDLP.R416J0

/-- KSS18 order polynomial `r343(u) = u^6 + 37u^3 + 343`. -/
def kss_r (u : ℤ) : ℤ :=
  u ^ 6 + 37 * u ^ 3 + 343

/-- KSS18 trace polynomial `t7(u) = u^4 + 16u + 7`. -/
def kss_t (u : ℤ) : ℤ :=
  u ^ 4 + 16 * u + 7

/-- KSS18 base-field polynomial `p21(u)` (degree 8). -/
def kss_p (u : ℤ) : ℤ :=
  u ^ 8 + 5 * u ^ 7 + 7 * u ^ 6 + 37 * u ^ 5 + 188 * u ^ 4 +
    259 * u ^ 3 + 343 * u ^ 2 + 1763 * u + 2401

/-- `p21(7k)/7` as an integer polynomial in `k`. -/
def kss_p7q (k : ℤ) : ℤ :=
  823543 * k ^ 8 + 588245 * k ^ 7 + 117649 * k ^ 6 + 88837 * k ^ 5 +
    64484 * k ^ 4 + 12691 * k ^ 3 + 2401 * k ^ 2 + 1763 * k + 343

lemma zmod7_r_eq_zero (x : ZMod 7) :
    x ^ 6 + 37 * x ^ 3 + 343 = 0 ↔ x = 0 := by
  revert x
  decide

lemma zmod7_t_eq_zero (x : ZMod 7) :
    x ^ 4 + 16 * x + 7 = 0 ↔ x = 0 := by
  revert x
  decide

lemma zmod3_q_eq_zero (x : ZMod 3) :
    823543 * x ^ 8 + 588245 * x ^ 7 + 117649 * x ^ 6 + 88837 * x ^ 5 +
      64484 * x ^ 4 + 12691 * x ^ 3 + 2401 * x ^ 2 + 1763 * x + 343 = 0 ↔
    x = 1 ∨ x = 2 := by
  revert x
  decide

lemma zmod3_eq_one_or_two_iff (k : ℤ) :
    ((k : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) ∨
      ((k : ℤ) : ZMod 3) = ((2 : ℤ) : ZMod 3) ↔
    k % 3 = 1 ∨ k % 3 = 2 := by
  have h1 := ZMod.intCast_eq_intCast_iff' k 1 3
  have h2 := ZMod.intCast_eq_intCast_iff' k 2 3
  norm_num at h1 h2
  constructor
  · rintro (h | h)
    · exact Or.inl (h1.mp h)
    · exact Or.inr (h2.mp h)
  · rintro (h | h)
    · exact Or.inl (h1.mpr h)
    · exact Or.inr (h2.mpr h)

/-- `7 | r343(u) <-> 7 | u`. -/
theorem r343_seven_iff (u : ℤ) : (7 : ℤ) ∣ kss_r u ↔ (7 : ℤ) ∣ u := by
  constructor
  · intro h
    have hz : ((kss_r u : ℤ) : ZMod 7) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (kss_r u) 7).mpr h
    have hpoly : ((kss_r u : ℤ) : ZMod 7) =
        (u : ZMod 7) ^ 6 + 37 * (u : ZMod 7) ^ 3 + 343 := by
      unfold kss_r
      push_cast
      ring
    rw [hpoly] at hz
    have hu0 : (u : ZMod 7) = 0 := (zmod7_r_eq_zero (u : ZMod 7)).mp hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp hu0
  · rintro ⟨k, rfl⟩
    refine ⟨16807 * k ^ 6 + 1813 * k ^ 3 + 49, ?_⟩
    unfold kss_r
    ring

/-- `343 | r343(u) <-> 7 | u`. -/
theorem r343_343_iff (u : ℤ) : (343 : ℤ) ∣ kss_r u ↔ (7 : ℤ) ∣ u := by
  constructor
  · intro h
    exact (r343_seven_iff u).mp (dvd_trans (by norm_num) h)
  · intro h
    obtain ⟨k, rfl⟩ := h
    refine ⟨343 * k ^ 6 + 37 * k ^ 3 + 1, ?_⟩
    unfold kss_r
    ring

/-- `7 | t7(u) <-> 7 | u`. -/
theorem t7_seven_iff (u : ℤ) : (7 : ℤ) ∣ kss_t u ↔ (7 : ℤ) ∣ u := by
  constructor
  · intro h
    have hz : ((kss_t u : ℤ) : ZMod 7) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (kss_t u) 7).mpr h
    have hpoly : ((kss_t u : ℤ) : ZMod 7) =
        (u : ZMod 7) ^ 4 + 16 * (u : ZMod 7) + 7 := by
      unfold kss_t
      push_cast
      ring
    rw [hpoly] at hz
    have hu0 : (u : ZMod 7) = 0 := (zmod7_t_eq_zero (u : ZMod 7)).mp hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp hu0
  · rintro ⟨k, rfl⟩
    refine ⟨343 * k ^ 4 + 16 * k + 1, ?_⟩
    unfold kss_t
    ring

lemma kss_p_seven_mul (k : ℤ) : kss_p (7 * k) = 7 * kss_p7q k := by
  unfold kss_p kss_p7q
  ring

lemma seven_mul_dvd_21_iff (q : ℤ) : (21 : ℤ) ∣ 7 * q ↔ (3 : ℤ) ∣ q := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    omega
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ring⟩

/-- For `u = 7k`, `21 | p21(7k) <-> k % 3 = 1 \/ k % 3 = 2`. -/
theorem p21_seven_mul_dvd_iff (k : ℤ) :
    (21 : ℤ) ∣ kss_p (7 * k) ↔ k % 3 = 1 ∨ k % 3 = 2 := by
  rw [kss_p_seven_mul, seven_mul_dvd_21_iff]
  have hz : (3 : ℤ) ∣ kss_p7q k ↔ ((kss_p7q k : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (kss_p7q k) 3).symm
  rw [hz]
  have hpoly : ((kss_p7q k : ℤ) : ZMod 3) =
      823543 * (k : ZMod 3) ^ 8 + 588245 * (k : ZMod 3) ^ 7 +
        117649 * (k : ZMod 3) ^ 6 + 88837 * (k : ZMod 3) ^ 5 +
        64484 * (k : ZMod 3) ^ 4 + 12691 * (k : ZMod 3) ^ 3 +
        2401 * (k : ZMod 3) ^ 2 + 1763 * (k : ZMod 3) + 343 := by
    unfold kss_p7q
    push_cast
    ring
  rw [hpoly]
  constructor
  · intro h
    have h12 : (k : ZMod 3) = ((1 : ℤ) : ZMod 3) ∨
        (k : ZMod 3) = ((2 : ℤ) : ZMod 3) :=
      (zmod3_q_eq_zero (k : ZMod 3)).mp h
    exact (zmod3_eq_one_or_two_iff k).mp h12
  · intro h
    exact (zmod3_q_eq_zero (k : ZMod 3)).mpr
      ((zmod3_eq_one_or_two_iff k).mpr h)

/-- Equivalent mod-21 form for `u = 7k`. -/
theorem p21_seven_mul_dvd_iff_mod21 (k : ℤ) :
    (21 : ℤ) ∣ kss_p (7 * k) ↔
      (7 * k) % 21 = 7 ∨ (7 * k) % 21 = 14 := by
  rw [p21_seven_mul_dvd_iff]
  omega

/-- At `u = 21m + 7`, `3 | p21(u)/21`. -/
theorem p21_mod21_7_quotient_dvd (m : ℤ) :
    (3 : ℤ) ∣ kss_p (21 * m + 7) / 21 := by
  have hp : kss_p (21 * m + 7) = 21 *
      (3 * (600362847 * m ^ 8 + 1743911127 * m ^ 7 +
        2210860008 * m ^ 6 + 1600189668 * m ^ 5 +
        724589901 * m ^ 4 + 210656880 * m ^ 3 +
        38492832 * m ^ 2 + 4052904 * m + 188884)) := by
    unfold kss_p
    ring
  rw [hp, Int.mul_ediv_cancel_left _ (by norm_num : (21 : ℤ) ≠ 0)]
  exact ⟨_, rfl⟩

/-- At `u = 21m + 7`, `3 | r343(u)/343`. -/
theorem r343_mod21_7_quotient_dvd (m : ℤ) :
    (3 : ℤ) ∣ kss_r (21 * m + 7) / 343 := by
  have hr : kss_r (21 * m + 7) = 343 *
      (3 * (83349 * m ^ 6 + 166698 * m ^ 5 + 138915 * m ^ 4 +
        62073 * m ^ 3 + 15768 * m ^ 2 + 2169 * m + 127)) := by
    unfold kss_r
    ring
  rw [hr, Int.mul_ediv_cancel_left _ (by norm_num : (343 : ℤ) ≠ 0)]
  exact ⟨_, rfl⟩

/-- At `u = 21m + 14`, `(p21(u)/21) % 3 = 1`. -/
theorem p21_mod21_14_quotient_mod3 (m : ℤ) :
    kss_p (21 * m + 14) / 21 % 3 = 1 := by
  have hp : kss_p (21 * m + 14) = 21 *
      (3 * (600362847 * m ^ 8 + 3344878719 * m ^ 7 +
        8147781495 * m ^ 6 + 11336232663 * m ^ 5 +
        9855796986 * m ^ 4 + 5484336417 * m ^ 3 +
        1908058579 * m ^ 2 + 379588169 * m + 33071270) + 1) := by
    unfold kss_p
    ring
  rw [hp, Int.mul_ediv_cancel_left _ (by norm_num : (21 : ℤ) ≠ 0)]
  omega

/-- At `u = 21m + 14`, `(r343(u)/343) % 3 = 1`. -/
theorem r343_mod21_14_quotient_mod3 (m : ℤ) :
    kss_r (21 * m + 14) / 343 % 3 = 1 := by
  have hr : kss_r (21 * m + 14) = 343 *
      (3 * (83349 * m ^ 6 + 333396 * m ^ 5 + 555660 * m ^ 4 +
        494253 * m ^ 3 + 247626 * m ^ 2 + 66300 * m + 7416) + 1) := by
    unfold kss_r
    ring
  rw [hr, Int.mul_ediv_cancel_left _ (by norm_num : (343 : ℤ) ≠ 0)]
  omega

/-- At `u = 21m + 14`, `3 | (u^2 + 5u + 7)` (the G1 cofactor numerator). -/
theorem mod21_14_cofactor_numerator_dvd (m : ℤ) :
    (3 : ℤ) ∣ (21 * m + 14) ^ 2 + 5 * (21 * m + 14) + 7 := by
  refine ⟨7 * (21 * m ^ 2 + 33 * m + 13), ?_⟩
  ring

/-- **T-8898 target theorem `ECDLP.R416J0.H3`**: packaged KSS18 mod-21
integrality classification, sharp obstruction at `u = 21m + 7`, and unique
prime-admissible class at `u = 21m + 14`. -/
theorem H3 :
    (∀ u : ℤ, (343 : ℤ) ∣ kss_r u ↔ (7 : ℤ) ∣ u) ∧
      (∀ u : ℤ, (7 : ℤ) ∣ kss_t u ↔ (7 : ℤ) ∣ u) ∧
      (∀ k : ℤ, (21 : ℤ) ∣ kss_p (7 * k) ↔ k % 3 = 1 ∨ k % 3 = 2) ∧
      (∀ k : ℤ, (21 : ℤ) ∣ kss_p (7 * k) ↔
        (7 * k) % 21 = 7 ∨ (7 * k) % 21 = 14) ∧
      (∀ m : ℤ, (3 : ℤ) ∣ kss_p (21 * m + 7) / 21 ∧
        (3 : ℤ) ∣ kss_r (21 * m + 7) / 343) ∧
      (∀ m : ℤ, kss_p (21 * m + 14) / 21 % 3 = 1 ∧
        kss_r (21 * m + 14) / 343 % 3 = 1 ∧
        (3 : ℤ) ∣ (21 * m + 14) ^ 2 + 5 * (21 * m + 14) + 7) :=
  ⟨r343_343_iff, t7_seven_iff, p21_seven_mul_dvd_iff,
   p21_seven_mul_dvd_iff_mod21,
   fun m => ⟨p21_mod21_7_quotient_dvd m, r343_mod21_7_quotient_dvd m⟩,
   fun m => ⟨p21_mod21_14_quotient_mod3 m,
     r343_mod21_14_quotient_mod3 m, mod21_14_cofactor_numerator_dvd m⟩⟩

end ECDLP.R416J0
