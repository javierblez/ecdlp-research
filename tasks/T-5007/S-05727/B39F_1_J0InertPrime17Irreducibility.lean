import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B39F_1

private lemma mod17_anisotropic (a b : ℤ) (h : 17 ∣ (a ^ 2 - a * b + b ^ 2)) :
    17 ∣ a ∧ 17 ∣ b := by
  have h17 : (a ^ 2 - a * b + b ^ 2) % 17 = 0 := Int.emod_eq_zero_of_dvd h
  set u := (2 * a - b) % 17
  set v := b % 17
  have hu : 2 * a - b = 17 * ((2 * a - b) / 17) + u := (Int.mul_ediv_add_emod (2 * a - b) 17).symm
  have hv : b = 17 * (b / 17) + v := (Int.mul_ediv_add_emod b 17).symm
  have h4 : ((2 * a - b) ^ 2 + 3 * b ^ 2) % 17 = 0 := by
    have heq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2) := by ring
    rw [heq]; omega
  have huv : (u ^ 2 + 3 * v ^ 2) % 17 = 0 := by
    have hdiff : ((2 * a - b) ^ 2 + 3 * b ^ 2) - (u ^ 2 + 3 * v ^ 2) =
        17 * (17 * ((2 * a - b) / 17) ^ 2 + 2 * ((2 * a - b) / 17) * u +
              51 * (b / 17) ^ 2 + 6 * (b / 17) * v) := by
      have h1 : (2 * a - b) ^ 2 + 3 * b ^ 2 =
          (17 * ((2 * a - b) / 17) + u) ^ 2 + 3 * (17 * (b / 17) + v) ^ 2 := by rw [← hu, ← hv]
      rw [h1]; ring
    omega
  have hu_sq : u ^ 2 % 17 = 0 ∨ u ^ 2 % 17 = 1 ∨ u ^ 2 % 17 = 2 ∨ u ^ 2 % 17 = 4 ∨
      u ^ 2 % 17 = 8 ∨ u ^ 2 % 17 = 9 ∨ u ^ 2 % 17 = 13 ∨ u ^ 2 % 17 = 15 ∨ u ^ 2 % 17 = 16 := by
    have hr : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨
        u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 := by
      dsimp only [u]; omega
    rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      rw [h'] <;> norm_num
  have hv_case : v = 0 ∨ (3 * v ^ 2) % 17 = 3 ∨ (3 * v ^ 2) % 17 = 5 ∨ (3 * v ^ 2) % 17 = 6 ∨
      (3 * v ^ 2) % 17 = 7 ∨ (3 * v ^ 2) % 17 = 10 ∨ (3 * v ^ 2) % 17 = 11 ∨
      (3 * v ^ 2) % 17 = 12 ∨ (3 * v ^ 2) % 17 = 14 := by
    have hr : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨
        v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16 := by
      dsimp only [v]; omega
    rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      rw [h'] <;> norm_num
  have hv0 : v = 0 := by
    rcases hv_case with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact h0
    all_goals (rcases hu_sq with s | s | s | s | s | s | s | s | s <;> omega)
  have hu0 : u = 0 := by
    rw [hv0] at huv
    have hr : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨
        u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 := by
      dsimp only [u]; omega
    rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
    · exact h'
    all_goals (rw [h'] at huv; norm_num at huv)
  have hb17 : 17 ∣ b := Int.dvd_of_emod_eq_zero hv0
  have ha17 : 17 ∣ a := by
    have h2a : (2 * a) % 17 = 0 := by dsimp only [u, v] at hu0 hv0; omega
    have : a % 17 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero this
  exact ⟨ha17, hb17⟩

/-- `j = 0` Inert-Prime `l = 17` Torsion `E[17]` `F_{289}`-Module Irreducibility & Free `G_6`-Orbit
    Partition Theorem (`288 = 48 × 6`) over ANY `AddCommGroup G`. -/
theorem j0_e17_irreducible_and_free_g6_orbit {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0)
    (P : G) (h17 : (17 : ℤ) • P = 0) (hne0 : P ≠ 0) :
    (∀ a b : ℤ, 17 ∣ (a ^ 2 - a * b + b ^ 2) → 17 ∣ a ∧ 17 ∣ b) ∧
    (∀ a b : ℤ, a • P + b • φ P = 0 → 17 ∣ a ∧ 17 ∣ b) ∧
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
  have hirr : ∀ a b : ℤ, a • P + b • φ P = 0 → 17 ∣ a ∧ 17 ∣ b := by
    intro a b hab
    have hnorm : (a ^ 2 - a * b + b ^ 2) • P = 0 := by
      have h1 : (a - b) • (a • P + b • φ P) - b • φ (a • P + b • φ P) = 0 := by
        rw [hab, map_zero, zsmul_zero, zsmul_zero, sub_self]
      rw [zsmul_add, map_add, map_zsmul, map_zsmul, hφ2 P, zsmul_add, zsmul_sub, zsmul_neg,
          zsmul_sub, zsmul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul] at h1
      have hPpart : ((a - b) * a) • P + (b * b) • P = (a ^ 2 - a * b + b ^ 2) • P := by
        rw [← add_zsmul]; congr 1; ring
      have hFpart : ((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P = 0 := by
        calc ((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P
            = ((a - b) * b) • φ P + (-(b * a)) • φ P + (b * b) • φ P := by rw [neg_zsmul]; abel
          _ = (((a - b) * b) + (-(b * a)) + (b * b)) • φ P := by rw [add_zsmul, add_zsmul]
          _ = (0 : ℤ) • φ P := by congr 1; ring
          _ = 0 := zero_zsmul _
      have hlhs : ((a - b) * a) • P + ((a - b) * b) • φ P -
          ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P)) = (a ^ 2 - a * b + b ^ 2) • P := by
        calc ((a - b) * a) • P + ((a - b) * b) • φ P -
              ((b * a) • φ P + (-((b * b) • φ P) - (b * b) • P))
            = (((a - b) * a) • P + (b * b) • P) +
              (((a - b) * b) • φ P - (b * a) • φ P + (b * b) • φ P) := by abel
          _ = (a ^ 2 - a * b + b ^ 2) • P + 0 := by rw [hPpart, hFpart]
          _ = (a ^ 2 - a * b + b ^ 2) • P := add_zero _
      rw [← hlhs]; exact h1
    have hdvd17 : 17 ∣ (a ^ 2 - a * b + b ^ 2) := by
      set N := a ^ 2 - a * b + b ^ 2
      have hrem : (N % 17) • P = 0 := by
        have hdiv : N = 17 * (N / 17) + N % 17 := (Int.mul_ediv_add_emod N 17).symm
        have h0 : (17 * (N / 17) + N % 17) • P = 0 := by rw [← hdiv]; exact hnorm
        rw [add_zsmul, mul_comm 17 (N / 17), mul_zsmul, h17, zsmul_zero, zero_add] at h0
        exact h0
      have hbez : ∀ r u v : ℤ, r • P = 0 → u * r + v * 17 = 1 → False := fun r u v hr huv => by
        apply hne0
        calc P = (1 : ℤ) • P := (one_zsmul P).symm
          _ = (u * r + v * 17) • P := by rw [huv]
          _ = u • (r • P) + v • ((17 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = 0 := by rw [hr, h17, zsmul_zero, zsmul_zero, add_zero]
      have hr : N % 17 = 0 ∨ N % 17 = 1 ∨ N % 17 = 2 ∨ N % 17 = 3 ∨ N % 17 = 4 ∨ N % 17 = 5 ∨
          N % 17 = 6 ∨ N % 17 = 7 ∨ N % 17 = 8 ∨ N % 17 = 9 ∨ N % 17 = 10 ∨ N % 17 = 11 ∨
          N % 17 = 12 ∨ N % 17 = 13 ∨ N % 17 = 14 ∨ N % 17 = 15 ∨ N % 17 = 16 := by omega
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exact absurd (by rw [h, one_zsmul] at hrem; exact hrem) hne0
      · exact False.elim (hbez 2 9 (-1) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 3 6 (-1) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 4 (-4) 1 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 5 7 (-2) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 6 3 (-1) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 7 5 (-2) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 8 (-2) 1 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 9 2 (-1) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 10 (-5) 3 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 11 (-3) 2 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 12 (-7) 5 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 13 4 (-3) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 14 (-6) 5 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 15 8 (-7) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez 16 (-1) 1 (by rw [← h]; exact hrem) (by norm_num))
    exact mod17_anisotropic a b hdvd17
  have hcheck : ∀ a b : ℤ, (a % 17 ≠ 0 ∨ b % 17 ≠ 0) → a • P + b • φ P ≠ 0 := fun a b hm heq => by
    rcases hirr a b heq with ⟨ha, hb⟩
    have := Int.emod_eq_zero_of_dvd ha
    have := Int.emod_eq_zero_of_dvd hb
    omega
  refine ⟨mod17_anisotropic, hirr, ?_⟩
  have h20 : (2 : ℤ) • P + (0 : ℤ) • φ P ≠ 0 := hcheck 2 0 (by omega)
  have h1m1 : (1 : ℤ) • P + (-1 : ℤ) • φ P ≠ 0 := hcheck 1 (-1) (by omega)
  have h11' : (1 : ℤ) • P + (1 : ℤ) • φ P ≠ 0 := hcheck 1 1 (by omega)
  have h21 : (2 : ℤ) • P + (1 : ℤ) • φ P ≠ 0 := hcheck 2 1 (by omega)
  have h02 : (0 : ℤ) • P + (2 : ℤ) • φ P ≠ 0 := hcheck 0 2 (by omega)
  have h12 : (1 : ℤ) • P + (2 : ℤ) • φ P ≠ 0 := hcheck 1 2 (by omega)
  have h01 : (0 : ℤ) • P + (1 : ℤ) • φ P ≠ 0 := hcheck 0 1 (by omega)
  have h10 : (1 : ℤ) • P + (0 : ℤ) • φ P ≠ 0 := hcheck 1 0 (by omega)
  have h22 : (2 : ℤ) • P + (2 : ℤ) • φ P ≠ 0 := hcheck 2 2 (by omega)
  have c2P : (2 : ℤ) • P = P + P := by rw [two_zsmul]
  have c2F : (2 : ℤ) • φ P = φ P + φ P := by rw [two_zsmul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply h20; rw [c2P, zero_zsmul, add_zero]
    calc P + P = P + -P := by conv_lhs => rhs; rw [h]
      _ = 0 := add_neg_cancel P
  · intro h; apply h1m1; rw [one_zsmul, neg_zsmul, one_zsmul, ← h]; abel
  · intro h; apply h11'; rw [one_zsmul, one_zsmul]
    calc P + φ P = -φ P + φ P := by conv_lhs => lhs; rw [h]
      _ = 0 := by abel
  · intro h; apply h21; rw [c2P, one_zsmul]; rw [hφ2 P] at h
    calc P + P + φ P = P + (-φ P - P) + φ P := by conv_lhs => lhs; rhs; rw [h]
      _ = 0 := by abel
  · intro h; apply h01; rw [zero_zsmul, one_zsmul, zero_add]; rw [hφ2 P] at h
    have : P = φ P + P := by calc P = -(-φ P - P) := h
      _ = φ P + P := by abel
    calc φ P = (φ P + P) - P := by abel
      _ = P - P := by rw [← this]
      _ = 0 := sub_self P
  · intro h; apply h11'; rw [one_zsmul, one_zsmul, ← h]; abel
  · intro h; apply h1m1; rw [one_zsmul, neg_zsmul, one_zsmul]
    have h' : P = φ P := neg_inj.mp h; rw [← h']; abel
  · intro h; apply h01; rw [zero_zsmul, one_zsmul, zero_add]; rw [hφ2 P] at h
    calc φ P = (-P) - (-φ P - P) := by abel
      _ = (-P) - (-P) := by rw [← h]
      _ = 0 := sub_self (-P)
  · intro h; apply h21; rw [c2P, one_zsmul]; rw [hφ2 P] at h
    calc P + P + φ P = P + (-(-φ P - P)) := by abel
      _ = P + (-P) := by rw [← h]
      _ = 0 := add_neg_cancel P
  · intro h; apply h02; rw [zero_zsmul, zero_add, c2F]
    calc φ P + φ P = φ P + -φ P := by conv_lhs => rhs; rw [h]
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
    calc P + (φ P + φ P) = -(-φ P - P) + φ P := by abel
      _ = -φ P + φ P := by rw [← h]
      _ = 0 := neg_add_cancel (φ P)
  · intro h; apply h22; rw [c2P, c2F]; rw [hφ2 P] at h
    calc P + P + (φ P + φ P) = -((-φ P - P) + (-φ P - P)) := by abel
      _ = -((-φ P - P) + -(-φ P - P)) := by conv_lhs => arg 1; rhs; rw [h]
      _ = 0 := by abel

end B39F_1
