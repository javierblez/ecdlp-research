import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B47F_1

private theorem zmod59_char_ne_zero :
    ∀ c : ZMod 59, c ^ 2 + c + 1 ≠ 0 := by
  decide

private theorem zmod59_coprime :
    ∀ x : ZMod 59, x ≠ 0 → Nat.Coprime x.val 59 := by
  decide

private theorem zmod59_inv_exists (x : ZMod 59) (hx : x ≠ 0) :
    ∃ y : ZMod 59, y * x = 1 := by
  have hc : Nat.Coprime x.val 59 := zmod59_coprime x hx
  refine ⟨((Nat.gcdA x.val 59 : ℤ) : ZMod 59), ?_⟩
  have hg := Nat.gcd_eq_gcd_ab x.val 59
  rw [hc.gcd_eq_one] at hg
  have hcast := congrArg (Int.cast (R := ZMod 59)) hg
  push_cast at hcast
  have h59 : (59 : ZMod 59) = 0 := rfl
  rw [h59, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
  simpa [mul_comm] using hcast.symm

private theorem zmod59_norm_eq_zero :
    ∀ a b : ZMod 59, a ^ 2 - a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  intro a b
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb
      have ha2 : a * a = 0 := by simpa [sq] using h
      by_cases ha : a = 0
      · exact ⟨ha, rfl⟩
      · rcases zmod59_inv_exists a ha with ⟨y, hy⟩
        have : a = 0 := by calc a = (y * a) * a := by rw [hy, one_mul]
          _ = y * (a * a) := by ring
          _ = 0 := by rw [ha2, mul_zero]
        exact absurd this ha
    · exfalso
      rcases zmod59_inv_exists b hb with ⟨y, hy⟩
      apply zmod59_char_ne_zero (-a * y)
      calc (-a * y) ^ 2 + (-a * y) + 1
          = (a ^ 2 - a * b + b ^ 2) * y ^ 2 + (1 - y * b) * (1 + y * b - a * y) := by ring
        _ = 0 * y ^ 2 + (1 - 1) * (1 + 1 - a * y) := by rw [h, hy]
        _ = 0 := by ring
  · rintro ⟨rfl, rfl⟩; ring

/-- `j = 0` Inert-Prime `l = 59` (`59 ≡ 2 mod 3`) `E[59]` `F_{3481}`-Irreducibility & Free
    `G_6`-Orbit Theorem over ANY `AddCommGroup G` with `φ^2 + φ + [1] = 0`. -/
theorem j0_inert_prime_59_e59_irreducibility {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ a b : ZMod 59, a ^ 2 - a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0) ∧
    (∀ P : G, (59 : ℤ) • P = 0 → P ≠ 0 →
      (∀ k : ℤ, φ P ≠ k • P) ∧
      (P ≠ -P ∧ P ≠ φ P ∧ P ≠ -φ P ∧ P ≠ φ (φ P) ∧ P ≠ -φ (φ P) ∧
       φ P ≠ -φ P ∧ φ P ≠ φ (φ P) ∧ φ P ≠ -φ (φ P) ∧ φ (φ P) ≠ -φ (φ P))) := by
  refine ⟨zmod59_norm_eq_zero, ?_⟩
  intro P h59 hP
  have hno_eig : ∀ k : ℤ, φ P ≠ k • P := by
    intro k hk
    have h2 : φ (φ P) = (k * k) • P := by
      rw [hk, map_zsmul, hk, ← mul_zsmul]
    have h0 : (k * k + k + 1) • P = 0 := by
      calc (k * k + k + 1) • P = (k * k) • P + k • P + P := by
            rw [add_zsmul, add_zsmul, one_zsmul]
        _ = φ (φ P) + φ P + P := by rw [h2, hk]
        _ = 0 := hcm P
    have hne : ((k * k + k + 1 : ℤ) : ZMod 59) ≠ 0 := by
      have := zmod59_char_ne_zero (k : ZMod 59)
      push_cast; simpa [sq] using this
    rcases zmod59_inv_exists _ hne with ⟨u, hu⟩
    have hdvd : ((59 : ℕ) : ℤ) ∣ ((u.val : ℤ) * (k * k + k + 1) - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 59).mp (by
        push_cast; simpa [ZMod.natCast_zmod_val] using sub_eq_zero.mpr hu)
    rcases hdvd with ⟨v, hv⟩
    have hv' : (u.val : ℤ) * (k * k + k + 1) - 1 = 59 * v := by simpa using hv
    have huv : (u.val : ℤ) * (k * k + k + 1) - 59 * v = 1 := by
      calc (u.val : ℤ) * (k * k + k + 1) - 59 * v
          = ((u.val : ℤ) * (k * k + k + 1) - 1) - 59 * v + 1 := by ring
        _ = 59 * v - 59 * v + 1 := by rw [hv']
        _ = 1 := by ring
    apply hP
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = ((u.val : ℤ) * (k * k + k + 1) - v * 59) • P := by
            rw [show (u.val : ℤ) * (k * k + k + 1) - v * 59 = 1 by rw [mul_comm v 59]; exact huv]
      _ = (u.val : ℤ) • ((k * k + k + 1) • P) - v • ((59 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [h0, h59, zsmul_zero, zsmul_zero, sub_self]
  have h2ne : (2 : ℤ) • P ≠ 0 := by
    intro h2
    apply hP
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = ((30 : ℤ) * 2 - 1 * 59) • P := by norm_num
      _ = (30 : ℤ) • ((2 : ℤ) • P) - (1 : ℤ) • ((59 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [h2, h59, zsmul_zero, zsmul_zero, sub_self]
  have hφne : φ P ≠ 0 := fun h0 => hno_eig 0 (by simpa using h0)
  have hφ59 : (59 : ℤ) • φ P = 0 := by rw [← map_zsmul, h59, map_zero]
  have hφ2_59 : (59 : ℤ) • φ (φ P) = 0 := by rw [← map_zsmul, hφ59, map_zero]
  have hφ2_ne : φ (φ P) ≠ 0 := by
    intro h0
    have := hcm P; rw [h0, zero_add] at this
    exact hno_eig (-1) (by rw [neg_zsmul, one_zsmul]; exact eq_neg_of_add_eq_zero_left this)
  have h2φ : (2 : ℤ) • φ P ≠ 0 := by
    intro h2
    apply hφne
    calc φ P = (1 : ℤ) • φ P := (one_zsmul _).symm
      _ = ((30 : ℤ) * 2 - 1 * 59) • φ P := by norm_num
      _ = (30 : ℤ) • ((2 : ℤ) • φ P) - (1 : ℤ) • ((59 : ℤ) • φ P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [h2, hφ59, zsmul_zero, zsmul_zero, sub_self]
  have h2φ2 : (2 : ℤ) • φ (φ P) ≠ 0 := by
    intro h2
    apply hφ2_ne
    calc φ (φ P) = (1 : ℤ) • φ (φ P) := (one_zsmul _).symm
      _ = ((30 : ℤ) * 2 - 1 * 59) • φ (φ P) := by norm_num
      _ = (30 : ℤ) • ((2 : ℤ) • φ (φ P)) - (1 : ℤ) • ((59 : ℤ) • φ (φ P)) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [h2, hφ2_59, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨hno_eig, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply h2ne; rw [two_zsmul]; calc P + P = P + (-P) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel P
  · exact fun h => hno_eig 1 (by simpa using h.symm)
  · intro h; apply hno_eig (-1)
    rw [neg_zsmul, one_zsmul]
    calc φ P = -(-φ P) := (neg_neg _).symm
      _ = -P := by rw [← h]
  · intro h; apply hno_eig (-2)
    have hc := hcm P; rw [← h] at hc
    rw [neg_zsmul, two_zsmul]
    calc φ P = (P + φ P + P) - (P + P) := by abel
      _ = 0 - (P + P) := by rw [hc]
      _ = -(P + P) := zero_sub _
  · intro h; apply hno_eig 0
    have hc := hcm P; rw [zero_zsmul]
    have hsum0 : φ (φ P) + P = 0 := by nth_rw 2 [h]; exact add_neg_cancel _
    calc φ P = (φ (φ P) + φ P + P) - (φ (φ P) + P) := by abel
      _ = 0 - 0 := by rw [hc, hsum0]
      _ = 0 := sub_self 0
  · intro h; apply h2φ; rw [two_zsmul]; calc φ P + φ P = φ P + (-φ P) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  · intro h; apply hno_eig (-30)
    have hc := hcm P; rw [← h] at hc
    have h2eq : (2 : ℤ) • φ P = -P := by
      rw [two_zsmul]; exact eq_neg_of_add_eq_zero_left (by calc φ P + φ P + P = φ P + φ P + P := rfl
        _ = 0 := hc)
    calc φ P = (1 : ℤ) • φ P := (one_zsmul _).symm
      _ = ((30 : ℤ) * 2 - 1 * 59) • φ P := by norm_num
      _ = (30 : ℤ) • ((2 : ℤ) • φ P) - (1 : ℤ) • ((59 : ℤ) • φ P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = (30 : ℤ) • (-P) - 0 := by rw [h2eq, hφ59, zsmul_zero]
      _ = (-30 : ℤ) • P := by rw [sub_zero, zsmul_neg, neg_zsmul]
  · intro h; apply hP
    have hc := hcm P
    have hsum0 : φ (φ P) + φ P = 0 := by nth_rw 2 [h]; exact add_neg_cancel _
    calc P = (φ (φ P) + φ P) + P := by rw [hsum0, zero_add]
      _ = 0 := hc
  · intro h; apply h2φ2; rw [two_zsmul]; calc φ (φ P) + φ (φ P) = φ (φ P) + (-φ (φ P)) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _

end B47F_1
