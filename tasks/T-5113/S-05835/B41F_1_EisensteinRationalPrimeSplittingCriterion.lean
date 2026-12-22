import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B41F_1

abbrev Eis := ℤ × ℤ

def eisMul (x y : Eis) : Eis :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eisConj (z : Eis) : Eis := (z.1 - z.2, -z.2)

def eisNorm (z : Eis) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

def EisUnit (u : Eis) : Prop := eisNorm u = 1

def EisIrred (π : Eis) : Prop :=
  ¬EisUnit π ∧ π ≠ (0, 0) ∧ ∀ x y : Eis, π = eisMul x y → EisUnit x ∨ EisUnit y

def EisAssoc (x y : Eis) : Prop := ∃ u : Eis, EisUnit u ∧ x = eisMul u y

private theorem eisNorm_nonneg (z : Eis) : 0 ≤ eisNorm z := by
  unfold eisNorm
  have h : 4 * (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2) = (2 * z.1 - z.2) ^ 2 + 3 * z.2 ^ 2 := by ring
  nlinarith [sq_nonneg (2 * z.1 - z.2), sq_nonneg z.2]

private theorem eisNorm_mul (x y : Eis) : eisNorm (eisMul x y) = eisNorm x * eisNorm y := by
  unfold eisNorm eisMul; ring

private theorem eisNorm_mod3_ne_two (z : Eis) : eisNorm z % 3 ≠ 2 := by
  unfold eisNorm
  have h : z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (z.1 + z.2) ^ 2 - 3 * z.1 * z.2 := by ring
  rw [h]
  have hm : ((z.1 + z.2) ^ 2 - 3 * z.1 * z.2) % 3 = ((z.1 + z.2) % 3) ^ 2 % 3 := by
    have h1 : (z.1 + z.2) ^ 2 - 3 * z.1 * z.2 =
        (z.1 + z.2) ^ 2 + 3 * (-(z.1 * z.2)) := by ring
    rw [h1, Int.add_mul_emod_self_left]
    simp [pow_two, Int.mul_emod]
  rw [hm]
  have hlt : 0 ≤ (z.1 + z.2) % 3 ∧ (z.1 + z.2) % 3 < 3 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hcases : (z.1 + z.2) % 3 = 0 ∨ (z.1 + z.2) % 3 = 1 ∨ (z.1 + z.2) % 3 = 2 := by omega
  rcases hcases with hc | hc | hc <;> rw [hc] <;> norm_num

private theorem eisUnit_six (u : Eis) (hu : EisUnit u) :
    u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (1, 1) ∨ u = (-1, -1) := by
  unfold EisUnit eisNorm at hu
  have h4 : (2 * u.1 - u.2) ^ 2 + 3 * u.2 ^ 2 = 4 := by linarith
  have hb : u.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * u.1 - u.2)]
  have hb_range : u.2 = -1 ∨ u.2 = 0 ∨ u.2 = 1 := by
    have : -1 ≤ u.2 ∧ u.2 ≤ 1 := by constructor <;> nlinarith
    omega
  rcases hb_range with hb1 | hb0 | hb2
  · have ha : (2 * u.1 + 1) ^ 2 = 1 := by rw [hb1] at h4; linarith
    have ha_r : u.1 = 0 ∨ u.1 = -1 := by
      have : (2 * u.1 + 1 - 1) * (2 * u.1 + 1 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> omega
    rcases ha_r with ha1 | ha2
    · right; right; right; left; exact Prod.ext ha1 hb1
    · right; right; right; right; right; exact Prod.ext ha2 hb1
  · have ha : u.1 ^ 2 = 1 := by rw [hb0] at h4; linarith
    have ha_r : u.1 = 1 ∨ u.1 = -1 := by
      have : (u.1 - 1) * (u.1 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> omega
    rcases ha_r with ha1 | ha2
    · left; exact Prod.ext ha1 hb0
    · right; left; exact Prod.ext ha2 hb0
  · have ha : (2 * u.1 - 1) ^ 2 = 1 := by rw [hb2] at h4; linarith
    have ha_r : u.1 = 1 ∨ u.1 = 0 := by
      have : (2 * u.1 - 1 - 1) * (2 * u.1 - 1 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> omega
    rcases ha_r with ha1 | ha2
    · right; right; right; right; left; exact Prod.ext ha1 hb2
    · right; right; left; exact Prod.ext ha2 hb2

private theorem eisIrred_of_prime_norm (π : Eis) (p : ℕ) (hp : Nat.Prime p)
    (hN : eisNorm π = (p : ℤ)) : EisIrred π := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_, ?_⟩
  · unfold EisUnit; omega
  · intro h0; rw [h0] at hN; unfold eisNorm at hN; norm_num at hN; omega
  · intro x y hxy
    have hmul : (p : ℤ) = eisNorm x * eisNorm y := by rw [← hN, hxy, eisNorm_mul]
    have hx0 := eisNorm_nonneg x
    have hy0 := eisNorm_nonneg y
    have hnat : p = (eisNorm x).toNat * (eisNorm y).toNat := by
      have h1 : ((eisNorm x).toNat : ℤ) = eisNorm x := Int.toNat_of_nonneg hx0
      have h2 : ((eisNorm y).toNat : ℤ) = eisNorm y := Int.toNat_of_nonneg hy0
      rw [← h1, ← h2] at hmul
      exact Int.ofNat.inj (by simpa [Int.natCast_mul] using hmul)
    rcases hp.eq_one_or_self_of_dvd (eisNorm x).toNat ⟨(eisNorm y).toNat, hnat⟩ with hx1 | hxp
    · left; unfold EisUnit; omega
    · right; unfold EisUnit
      have hy1 : (eisNorm y).toNat = 1 := by nlinarith
      omega

/-- Complete Eisenstein `ℤ[ω]` Rational Prime Splitting Dichotomy (`p = 3` Ramifies, `p ≡ 2 mod 3`
    Inert Irreducible, `p = N(π) ≡ 1 mod 3` Splits into Two Non-Associate Eisenstein Primes). -/
theorem eisenstein_rational_prime_splitting_dichotomy :
    ((3, 0) = eisMul (1, 1) (eisMul (1, -1) (1, -1)) ∧
      EisUnit (1, 1) ∧ EisIrred (1, -1) ∧ EisAssoc (1, -1) (eisConj (1, -1))) ∧
    (∀ p : ℕ, Nat.Prime p → p % 3 = 2 → EisIrred ((p : ℤ), 0)) ∧
    (∀ (π : Eis) (p : ℕ), Nat.Prime p → p % 3 = 1 → eisNorm π = (p : ℤ) →
      eisMul π (eisConj π) = ((p : ℤ), 0) ∧
      EisIrred π ∧ EisIrred (eisConj π) ∧ ¬EisAssoc π (eisConj π)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by decide, by unfold EisUnit eisNorm; norm_num, ?_, ?_⟩
    · exact eisIrred_of_prime_norm (1, -1) 3 (by decide) (by unfold eisNorm; norm_num)
    · exact ⟨(0, -1), by unfold EisUnit eisNorm; norm_num, by decide⟩
  · intro p hp hp2
    have hNp : eisNorm ((p : ℤ), 0) = (p : ℤ) ^ 2 := by unfold eisNorm; ring
    have hge2 : 2 ≤ p := hp.two_le
    refine ⟨?_, ?_, ?_⟩
    · unfold EisUnit; rw [hNp]; nlinarith
    · intro h0; have := congrArg Prod.fst h0; dsimp at this; omega
    · intro x y hxy
      have hmul : (p : ℤ) ^ 2 = eisNorm x * eisNorm y := by rw [← hNp, hxy, eisNorm_mul]
      have hx0 := eisNorm_nonneg x
      have hy0 := eisNorm_nonneg y
      have hnat : p * p = (eisNorm x).toNat * (eisNorm y).toNat := by
        have h1 : ((eisNorm x).toNat : ℤ) = eisNorm x := Int.toNat_of_nonneg hx0
        have h2 : ((eisNorm y).toNat : ℤ) = eisNorm y := Int.toNat_of_nonneg hy0
        nlinarith
      have hxn_dvd : (eisNorm x).toNat ∣ p ^ 2 := ⟨(eisNorm y).toNat, by rw [sq]; exact hnat⟩
      rcases (Nat.dvd_prime_pow hp).mp hxn_dvd with ⟨k, hk2, hxk⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · left; unfold EisUnit; simp at hxk; omega
      · exfalso
        simp at hxk
        have hNx : eisNorm x = (p : ℤ) := by omega
        have hmod : eisNorm x % 3 = 2 := by rw [hNx]; omega
        exact eisNorm_mod3_ne_two x hmod
      · right; unfold EisUnit
        have hy1 : (eisNorm y).toNat = 1 := by
          rw [hxk, sq] at hnat
          have hppos : 0 < p * p := by nlinarith
          nlinarith
        omega
  · intro π p hp hp1 hN
    have hconjN : eisNorm (eisConj π) = (p : ℤ) := by
      rw [← hN]; unfold eisNorm eisConj; ring
    refine ⟨?_, eisIrred_of_prime_norm π p hp hN,
            eisIrred_of_prime_norm (eisConj π) p hp hconjN, ?_⟩
    · apply Prod.ext
      · dsimp only [eisMul, eisConj]; rw [← hN]; unfold eisNorm; ring
      · dsimp only [eisMul, eisConj]; ring
    · rintro ⟨u, hu, hEq⟩
      rcases eisUnit_six u hu with rfl | rfl | rfl | rfl | rfl | rfl
      · -- u = (1, 0): (a, b) = (a - b, -b) => b = 0 => N = a^2 = p, impossible for prime p!
        have h2 := congrArg Prod.snd hEq; dsimp [eisMul, eisConj] at h2
        have hb : π.2 = 0 := by omega
        unfold eisNorm at hN; rw [hb] at hN
        have hsq : p = (π.1.natAbs) ^ 2 := by
          exact_mod_cast (show (p : ℤ) = (π.1.natAbs : ℤ) ^ 2 by rw [Int.natAbs_sq]; linarith)
        have hnd : π.1.natAbs ∣ p := ⟨π.1.natAbs, by rw [sq] at hsq; exact hsq⟩
        rcases hp.eq_one_or_self_of_dvd _ hnd with h1 | hself
        · rw [h1] at hsq; have := hp.two_le; omega
        · rw [hself] at hsq; have := hp.two_le; nlinarith
      · -- u = (-1, 0): (a, b) = (b - a, b) => 2a = b => N = 3*a^2 = p => p % 3 = 0!
        have h1 := congrArg Prod.fst hEq; dsimp [eisMul, eisConj] at h1
        have h2a : π.2 = 2 * π.1 := by omega
        unfold eisNorm at hN; rw [h2a] at hN
        have hp3 : (p : ℤ) = 3 * π.1 ^ 2 := by linarith
        omega
      · -- u = (0, 1): (a, b) = (b, a) => a = b => N = a^2 = p, impossible!
        have h1 := congrArg Prod.fst hEq; dsimp [eisMul, eisConj] at h1
        have hab : π.1 = π.2 := by omega
        unfold eisNorm at hN; rw [hab] at hN
        have hsq : p = (π.2.natAbs) ^ 2 := by
          exact_mod_cast (show (p : ℤ) = (π.2.natAbs : ℤ) ^ 2 by rw [Int.natAbs_sq]; linarith)
        have hnd : π.2.natAbs ∣ p := ⟨π.2.natAbs, by rw [sq] at hsq; exact hsq⟩
        rcases hp.eq_one_or_self_of_dvd _ hnd with h1 | hself
        · rw [h1] at hsq; have := hp.two_le; omega
        · rw [hself] at hsq; have := hp.two_le; nlinarith
      · -- u = (0, -1): (a, b) = (-b, -a) => a = -b => N = 3*b^2 = p => p % 3 = 0!
        have h1 := congrArg Prod.fst hEq; dsimp [eisMul, eisConj] at h1
        have hab : π.1 = -π.2 := by omega
        unfold eisNorm at hN; rw [hab] at hN
        have hp3 : (p : ℤ) = 3 * π.2 ^ 2 := by linarith
        omega
      · -- u = (1, 1): (a, b) = (a, a - b) => 2b = a => N = 3*b^2 = p => p % 3 = 0!
        have h2 := congrArg Prod.snd hEq; dsimp [eisMul, eisConj] at h2
        have hab : π.1 = 2 * π.2 := by omega
        unfold eisNorm at hN; rw [hab] at hN
        have hp3 : (p : ℤ) = 3 * π.2 ^ 2 := by linarith
        omega
      · -- u = (-1, -1): (a, b) = (-a, b - a) => a = 0 => N = b^2 = p, impossible!
        have h1 := congrArg Prod.fst hEq; dsimp [eisMul, eisConj] at h1
        have ha : π.1 = 0 := by omega
        unfold eisNorm at hN; rw [ha] at hN
        have hsq : p = (π.2.natAbs) ^ 2 := by
          exact_mod_cast (show (p : ℤ) = (π.2.natAbs : ℤ) ^ 2 by rw [Int.natAbs_sq]; linarith)
        have hnd : π.2.natAbs ∣ p := ⟨π.2.natAbs, by rw [sq] at hsq; exact hsq⟩
        rcases hp.eq_one_or_self_of_dvd _ hnd with h1 | hself
        · rw [h1] at hsq; have := hp.two_le; omega
        · rw [hself] at hsq; have := hp.two_le; nlinarith

end B41F_1
