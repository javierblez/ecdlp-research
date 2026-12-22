import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B36H_2

private lemma mod5_anisotropic (a b : ℤ) (h : 5 ∣ (a ^ 2 - a * b + b ^ 2)) :
    5 ∣ a ∧ 5 ∣ b := by
  have h5 : (a ^ 2 - a * b + b ^ 2) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  set ra := a % 5
  set rb := b % 5
  have hqa : a = 5 * (a / 5) + ra := (Int.mul_ediv_add_emod a 5).symm
  have hqb : b = 5 * (b / 5) + rb := (Int.mul_ediv_add_emod b 5).symm
  have hrem : (ra ^ 2 - ra * rb + rb ^ 2) % 5 = 0 := by
    have hdiff : (a ^ 2 - a * b + b ^ 2) - (ra ^ 2 - ra * rb + rb ^ 2) =
        5 * (5 * (a / 5) ^ 2 + 2 * (a / 5) * ra - 5 * (a / 5) * (b / 5) - (a / 5) * rb -
             ra * (b / 5) + 5 * (b / 5) ^ 2 + 2 * (b / 5) * rb) := by
      have h1 : a ^ 2 - a * b + b ^ 2 = (5 * (a / 5) + ra) ^ 2 - (5 * (a / 5) + ra) * (5 * (b / 5) + rb) +
          (5 * (b / 5) + rb) ^ 2 := by rw [← hqa, ← hqb]
      rw [h1]; ring
    omega
  have hra : ra = 0 ∨ ra = 1 ∨ ra = 2 ∨ ra = 3 ∨ ra = 4 := by dsimp only [ra]; omega
  have hrb : rb = 0 ∨ rb = 1 ∨ rb = 2 ∨ rb = 3 ∨ rb = 4 := by dsimp only [rb]; omega
  have h0 : ra = 0 ∧ rb = 0 := by
    rcases hra with h1 | h1 | h1 | h1 | h1 <;> rcases hrb with h2 | h2 | h2 | h2 | h2
    all_goals first
      | exact ⟨h1, h2⟩
      | (rw [h1, h2] at hrem; norm_num at hrem)
  exact ⟨Int.dvd_of_emod_eq_zero h0.1, Int.dvd_of_emod_eq_zero h0.2⟩

/-- `j = 0` Inert-Prime `l = 5` Torsion `E[5]` `F_{25}`-Module Irreducibility & Free `G_6`-Orbit
    Partition Theorem (`24 = 4 × 6`) over ANY `AddCommGroup G`. -/
theorem j0_e5_irreducible_and_free_g6_orbit {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0)
    (P : G) (h5 : (5 : ℤ) • P = 0) (hne0 : P ≠ 0) :
    (∀ a b : ℤ, a • P + b • φ P = 0 → 5 ∣ a ∧ 5 ∣ b) ∧
    (P ≠ -P ∧ P ≠ φ P ∧ P ≠ -φ P ∧ P ≠ φ (φ P) ∧ P ≠ -φ (φ P) ∧
     -P ≠ φ P ∧ -P ≠ -φ P ∧ -P ≠ φ (φ P) ∧ -P ≠ -φ (φ P) ∧
     φ P ≠ -φ P ∧ φ P ≠ φ (φ P) ∧ φ P ≠ -φ (φ P) ∧
     -φ P ≠ φ (φ P) ∧ -φ P ≠ -φ (φ P) ∧
     φ (φ P) ≠ -φ (φ P)) := by
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have hirr : ∀ a b : ℤ, a • P + b • φ P = 0 → 5 ∣ a ∧ 5 ∣ b := by
    intro a b hab
    have hnorm : (a ^ 2 - a * b + b ^ 2) • P = 0 := by
      have h1 : (a - b) • (a • P + b • φ P) - b • φ (a • P + b • φ P) = 0 := by
        rw [hab, map_zero, zsmul_zero, zsmul_zero, sub_self]
      rw [zsmul_add, map_add, map_zsmul, map_zsmul, hφ2 P, zsmul_add, zsmul_sub, zsmul_neg,
          zsmul_sub, zsmul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul] at h1
      have hlhs : ((a - b) * a) • P + ((a - b) * b) • φ P -
          ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P)) =
          (a ^ 2 - a * b + b ^ 2) • P := by
        have hPpart : ((a - b) * a) • P + (b * b) • P = (a ^ 2 - a * b + b ^ 2) • P := by
          rw [← add_zsmul]; congr 1; ring
        have hFpart : ((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P = 0 := by
          calc ((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P
              = ((a - b) * b) • φ P + (-(b * a)) • φ P + (b * b) • φ P := by rw [neg_zsmul]; abel
            _ = (((a - b) * b) + (-(b * a)) + (b * b)) • φ P := by rw [add_zsmul, add_zsmul]
            _ = (0 : ℤ) • φ P := by congr 1; ring
            _ = 0 := zero_zsmul _
        calc ((a - b) * a) • P + ((a - b) * b) • φ P -
              ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P))
            = (((a - b) * a) • P + (b * b) • P) +
              (((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P) := by abel
          _ = (a ^ 2 - a * b + b ^ 2) • P + 0 := by rw [hPpart, hFpart]
          _ = (a ^ 2 - a * b + b ^ 2) • P := add_zero _
      rw [← hlhs]; exact h1
    have hdvd5 : 5 ∣ (a ^ 2 - a * b + b ^ 2) := by
      set N := a ^ 2 - a * b + b ^ 2
      have hrem : (N % 5) • P = 0 := by
        have hdiv : N = 5 * (N / 5) + N % 5 := (Int.mul_ediv_add_emod N 5).symm
        have h0 : (5 * (N / 5) + N % 5) • P = 0 := by rw [← hdiv]; exact hnorm
        rw [add_zsmul, mul_comm 5 (N / 5), mul_zsmul, h5, zsmul_zero, zero_add] at h0
        exact h0
      have hr_range : N % 5 = 0 ∨ N % 5 = 1 ∨ N % 5 = 2 ∨ N % 5 = 3 ∨ N % 5 = 4 := by omega
      rcases hr_range with h0 | h1 | h2 | h3 | h4
      · exact Int.dvd_of_emod_eq_zero h0
      · rw [h1, one_zsmul] at hrem; exact absurd hrem hne0
      · exfalso; apply hne0
        calc P = (1 : ℤ) • P := (one_zsmul P).symm
          _ = ((3 : ℤ) * 2 + (-1 : ℤ) * 5) • P := rfl
          _ = (3 : ℤ) • ((2 : ℤ) • P) + (-1 : ℤ) • ((5 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = 0 := by rw [← h2, hrem, h5, zsmul_zero, zsmul_zero, add_zero]
      · exfalso; apply hne0
        calc P = (1 : ℤ) • P := (one_zsmul P).symm
          _ = ((2 : ℤ) * 3 + (-1 : ℤ) * 5) • P := rfl
          _ = (2 : ℤ) • ((3 : ℤ) • P) + (-1 : ℤ) • ((5 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = 0 := by rw [← h3, hrem, h5, zsmul_zero, zsmul_zero, add_zero]
      · exfalso; apply hne0
        calc P = (1 : ℤ) • P := (one_zsmul P).symm
          _ = ((-1 : ℤ) * 4 + (1 : ℤ) * 5) • P := rfl
          _ = (-1 : ℤ) • ((4 : ℤ) • P) + (1 : ℤ) • ((5 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = 0 := by rw [← h4, hrem, h5, zsmul_zero, zsmul_zero, add_zero]
    exact mod5_anisotropic a b hdvd5
  have hneq : ∀ a b : ℤ, ¬(5 ∣ a ∧ 5 ∣ b) → a • P + b • φ P ≠ 0 := fun a b hnd heq => hnd (hirr a b heq)
  have hcheck : ∀ a b : ℤ, (a % 5 ≠ 0 ∨ b % 5 ≠ 0) → a • P + b • φ P ≠ 0 := fun a b hm =>
    hneq a b (fun ⟨ha, hb⟩ => by
      have := Int.emod_eq_zero_of_dvd ha
      have := Int.emod_eq_zero_of_dvd hb
      omega)
  refine ⟨hirr, ?_⟩
  have h20 : (2 : ℤ) • P + (0 : ℤ) • φ P ≠ 0 := hcheck 2 0 (by omega)
  have h1m1 : (1 : ℤ) • P + (-1 : ℤ) • φ P ≠ 0 := hcheck 1 (-1) (by omega)
  have h11 : (1 : ℤ) • P + (1 : ℤ) • φ P ≠ 0 := hcheck 1 1 (by omega)
  have h21 : (2 : ℤ) • P + (1 : ℤ) • φ P ≠ 0 := hcheck 2 1 (by omega)
  have h02 : (0 : ℤ) • P + (2 : ℤ) • φ P ≠ 0 := hcheck 0 2 (by omega)
  have h12 : (1 : ℤ) • P + (2 : ℤ) • φ P ≠ 0 := hcheck 1 2 (by omega)
  have h01 : (0 : ℤ) • P + (1 : ℤ) • φ P ≠ 0 := hcheck 0 1 (by omega)
  have h10 : (1 : ℤ) • P + (0 : ℤ) • φ P ≠ 0 := hcheck 1 0 (by omega)
  have h22 : (2 : ℤ) • P + (2 : ℤ) • φ P ≠ 0 := hcheck 2 2 (by omega)
  -- Helper to reduce any G_6-orbit equality to (a•P + b•φ P = 0):
  have c2P : (2 : ℤ) • P = P + P := by rw [two_zsmul]
  have c2F : (2 : ℤ) • φ P = φ P + φ P := by rw [two_zsmul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply h20; rw [c2P, zero_zsmul, add_zero]; calc P + P = P + -P := by conv_lhs => rhs; rw [h]
      _ = 0 := add_neg_cancel P
  · intro h; apply h1m1; rw [one_zsmul, neg_zsmul, one_zsmul]; rw [← h]; abel
  · intro h; apply h11; rw [one_zsmul, one_zsmul]; calc P + φ P = -φ P + φ P := by conv_lhs => lhs; rw [h]
      _ = 0 := by abel
  · intro h; apply h21; rw [c2P, one_zsmul]; rw [hφ2 P] at h; calc P + P + φ P = P + (-φ P - P) + φ P := by conv_lhs => lhs; rhs; rw [h]
      _ = 0 := by abel
  · intro h; apply h01; rw [zero_zsmul, one_zsmul, zero_add]; rw [hφ2 P] at h
    have : P = φ P + P := by calc P = -(-φ P - P) := h
      _ = φ P + P := by abel
    calc φ P = (φ P + P) - P := by abel
      _ = P - P := by rw [← this]
      _ = 0 := sub_self P
  · intro h; apply h11; rw [one_zsmul, one_zsmul, ← h]; abel
  · intro h; apply h1m1; rw [one_zsmul, neg_zsmul, one_zsmul]; have h' : P = φ P := neg_inj.mp h; rw [← h']; abel
  · intro h; apply h01; rw [zero_zsmul, one_zsmul, zero_add]; rw [hφ2 P] at h
    calc φ P = (-P) - (-φ P - P) := by abel
      _ = (-P) - (-P) := by rw [← h]
      _ = 0 := sub_self (-P)
  · intro h; apply h21; rw [c2P, one_zsmul]; rw [hφ2 P] at h
    calc P + P + φ P = P + (φ P + P) := by abel
      _ = P + (-(-φ P - P)) := by abel
      _ = P + (-P) := by rw [← h]
      _ = 0 := add_neg_cancel P
  · intro h; apply h02; rw [zero_zsmul, zero_add, c2F]; calc φ P + φ P = φ P + -φ P := by conv_lhs => rhs; rw [h]
      _ = 0 := add_neg_cancel (φ P)
  · intro h; apply h12; rw [one_zsmul, c2F]; rw [hφ2 P] at h
    calc P + (φ P + φ P) = P + (φ P + (-φ P - P)) := by conv_lhs => rhs; rhs; rw [h]
      _ = 0 := by abel
  · intro h; apply h10; rw [one_zsmul, zero_zsmul, add_zero]; rw [hφ2 P] at h
    calc P = -(-φ P - P) - φ P := by abel
      _ = φ P - φ P := by rw [← h]
      _ = 0 := sub_self (φ P)
  · intro h; apply h10; rw [one_zsmul, zero_zsmul, add_zero]; rw [hφ2 P] at h
    calc P = -φ P - (-φ P - P) := by abel
      _ = -φ P - (-φ P) := by rw [← h]
      _ = 0 := sub_self (-φ P)
  · intro h; apply h12; rw [one_zsmul, c2F]; rw [hφ2 P] at h
    calc P + (φ P + φ P) = (φ P + P) + φ P := by abel
      _ = -(-φ P - P) + φ P := by abel
      _ = -φ P + φ P := by rw [← h]
      _ = 0 := neg_add_cancel (φ P)
  · intro h; apply h22; rw [c2P, c2F]; rw [hφ2 P] at h
    calc P + P + (φ P + φ P) = -((-φ P - P) + (-φ P - P)) := by abel
      _ = -((-φ P - P) + -(-φ P - P)) := by conv_lhs => arg 1; rhs; rw [h]
      _ = 0 := by abel

end B36H_2
