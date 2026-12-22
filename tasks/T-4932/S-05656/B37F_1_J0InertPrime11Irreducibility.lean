import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B37F_1

private lemma mod11_anisotropic (a b : ℤ) (h : 11 ∣ (a ^ 2 - a * b + b ^ 2)) :
    11 ∣ a ∧ 11 ∣ b := by
  have h11 : (a ^ 2 - a * b + b ^ 2) % 11 = 0 := Int.emod_eq_zero_of_dvd h
  -- Use 4*(a^2 - a*b + b^2) = (2*a - b)^2 + 3*b^2 (reduces 121 cases to 11 + 11!!):
  set u := (2 * a - b) % 11
  set v := b % 11
  have hu : 2 * a - b = 11 * ((2 * a - b) / 11) + u := (Int.mul_ediv_add_emod (2 * a - b) 11).symm
  have hv : b = 11 * (b / 11) + v := (Int.mul_ediv_add_emod b 11).symm
  have h4 : ((2 * a - b) ^ 2 + 3 * b ^ 2) % 11 = 0 := by
    have heq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2) := by ring
    rw [heq]; omega
  have huv : (u ^ 2 + 3 * v ^ 2) % 11 = 0 := by
    have hdiff : ((2 * a - b) ^ 2 + 3 * b ^ 2) - (u ^ 2 + 3 * v ^ 2) =
        11 * (11 * ((2 * a - b) / 11) ^ 2 + 2 * ((2 * a - b) / 11) * u +
              33 * (b / 11) ^ 2 + 6 * (b / 11) * v) := by
      have h1 : (2 * a - b) ^ 2 + 3 * b ^ 2 =
          (11 * ((2 * a - b) / 11) + u) ^ 2 + 3 * (11 * (b / 11) + v) ^ 2 := by rw [← hu, ← hv]
      rw [h1]; ring
    omega
  -- Check squares mod 11 are {0, 1, 3, 4, 5, 9}, and -3*v^2 mod 11 is in {0, 8, 2, 10, 7, 6} -> ONLY 0 overlaps!!
  have hu_sq : u ^ 2 % 11 = 0 ∨ u ^ 2 % 11 = 1 ∨ u ^ 2 % 11 = 3 ∨ u ^ 2 % 11 = 4 ∨
      u ^ 2 % 11 = 5 ∨ u ^ 2 % 11 = 9 := by
    have hr : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 := by
      dsimp only [u]; omega
    rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] <;> norm_num
  have hv_case : v = 0 ∨ (3 * v ^ 2) % 11 = 3 ∨ (3 * v ^ 2) % 11 = 1 ∨ (3 * v ^ 2) % 11 = 5 ∨
      (3 * v ^ 2) % 11 = 4 ∨ (3 * v ^ 2) % 11 = 9 := by
    have hr : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by
      dsimp only [v]; omega
    rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] <;> norm_num
  have hv0 : v = 0 := by
    rcases hv_case with h0 | h1 | h2 | h3 | h4 | h5
    · exact h0
    all_goals (rcases hu_sq with s | s | s | s | s | s <;> omega)
  have hu0 : u = 0 := by
    rw [hv0] at huv
    have hr : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 := by
      dsimp only [u]; omega
    rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
    · exact h'
    all_goals (rw [h'] at huv; norm_num at huv)
  have hb11 : 11 ∣ b := Int.dvd_of_emod_eq_zero hv0
  have ha11 : 11 ∣ a := by
    have h2a : (2 * a) % 11 = 0 := by dsimp only [u, v] at hu0 hv0; omega
    have : a % 11 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero this
  exact ⟨ha11, hb11⟩

/-- `j = 0` Inert-Prime `l = 11` Torsion `E[11]` `F_{121}`-Module Irreducibility & Free `G_6`-Orbit
    Partition Theorem (`120 = 20 × 6`) over ANY `AddCommGroup G`. -/
theorem j0_e11_irreducible_and_free_g6_orbit {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0)
    (P : G) (h11 : (11 : ℤ) • P = 0) (hne0 : P ≠ 0) :
    (∀ a b : ℤ, 11 ∣ (a ^ 2 - a * b + b ^ 2) → 11 ∣ a ∧ 11 ∣ b) ∧
    (∀ a b : ℤ, a • P + b • φ P = 0 → 11 ∣ a ∧ 11 ∣ b) ∧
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
  have hirr : ∀ a b : ℤ, a • P + b • φ P = 0 → 11 ∣ a ∧ 11 ∣ b := by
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
    have hdvd11 : 11 ∣ (a ^ 2 - a * b + b ^ 2) := by
      set N := a ^ 2 - a * b + b ^ 2
      have hrem : (N % 11) • P = 0 := by
        have hdiv : N = 11 * (N / 11) + N % 11 := (Int.mul_ediv_add_emod N 11).symm
        have h0 : (11 * (N / 11) + N % 11) • P = 0 := by rw [← hdiv]; exact hnorm
        rw [add_zsmul, mul_comm 11 (N / 11), mul_zsmul, h11, zsmul_zero, zero_add] at h0
        exact h0
      have hbez_kill : ∀ r u v : ℤ, r • P = 0 → u * r + v * 11 = 1 → False := fun r u v hr huv => by
        apply hne0
        calc P = (1 : ℤ) • P := (one_zsmul P).symm
          _ = (u * r + v * 11) • P := by rw [huv]
          _ = u • (r • P) + v • ((11 : ℤ) • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
          _ = 0 := by rw [hr, h11, zsmul_zero, zsmul_zero, add_zero]
      have hr : N % 11 = 0 ∨ N % 11 = 1 ∨ N % 11 = 2 ∨ N % 11 = 3 ∨ N % 11 = 4 ∨ N % 11 = 5 ∨
          N % 11 = 6 ∨ N % 11 = 7 ∨ N % 11 = 8 ∨ N % 11 = 9 ∨ N % 11 = 10 := by omega
      rcases hr with h | h | h | h | h | h | h | h | h | h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exact absurd (by rw [h, one_zsmul] at hrem; exact hrem) hne0
      · exact False.elim (hbez_kill 2 6 (-1) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez_kill 3 4 (-1) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez_kill 4 3 (-1) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez_kill 5 (-2) 1 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez_kill 6 2 (-1) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez_kill 7 (-3) 2 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez_kill 8 (-4) 3 (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez_kill 9 5 (-4) (by rw [← h]; exact hrem) (by norm_num))
      · exact False.elim (hbez_kill 10 (-1) 1 (by rw [← h]; exact hrem) (by norm_num))
    exact mod11_anisotropic a b hdvd11
  have hcheck : ∀ a b : ℤ, (a % 11 ≠ 0 ∨ b % 11 ≠ 0) → a • P + b • φ P ≠ 0 := fun a b hm heq => by
    rcases hirr a b heq with ⟨ha, hb⟩
    have := Int.emod_eq_zero_of_dvd ha
    have := Int.emod_eq_zero_of_dvd hb
    omega
  refine ⟨mod11_anisotropic, hirr, ?_⟩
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

end B37F_1
