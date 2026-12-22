import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B60D_2

def psi157 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + φ P

def psi157d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P - φ P

/-- `j = 0` Split-Prime `l = 157` (`[13 + ω]` / `[12 - ω]`, `44*25 - 7*157 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j0_e157_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0)
    (h157G : ∀ P : G, (157 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-Q - φ Q)) :
    (∀ P Q : G, e (psi157 φ P) Q = e P (psi157d φ Q) ∧ e (psi157d φ P) Q = e P (psi157 φ Q)) ∧
    (∀ P Q : G, psi157 φ P = 0 → psi157 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi157d φ P = 0 → psi157d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((44 : ℤ) • psi157d φ P) ((44 : ℤ) • psi157 φ Q) *
                        e ((44 : ℤ) • psi157 φ P) ((44 : ℤ) • psi157d φ Q)) ∧
    (∀ P : G, e P (φ P) = (e ((44 : ℤ) • psi157d φ P) ((44 : ℤ) • psi157 φ P)) ^ (25 : ℤ)) ∧
    (∀ P : G, (psi157 φ P = 0 ∨ psi157d φ P = 0) → e P (φ P) = 1) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h157e : ∀ P Q : G, (e P Q) ^ (157 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 157 P Q, h157G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi157 φ P) Q = e P (psi157d φ Q) := fun P Q => by
    unfold psi157 psi157d
    rw [haddL, hsmulL, hadj P Q, ← hsmulR, ← haddR]
    congr 1
    have h13 : (13 : ℤ) • Q = (12 : ℤ) • Q + Q := by
      calc (13 : ℤ) • Q = (12 + 1 : ℤ) • Q := by norm_num
        _ = (12 : ℤ) • Q + Q := by rw [add_zsmul, one_zsmul]
    rw [h13]; abel
  have hadj2 : ∀ P Q : G, e (psi157d φ P) Q = e P (psi157 φ Q) := fun P Q => by
    unfold psi157 psi157d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-φ P) Q = e P (Q + φ Q) := by
      have h1 : -φ P = (-1 : ℤ) • φ P := by simp
      rw [h1, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_one_zsmul]; abel
    rw [hneg, ← hsmulR, ← haddR]
    congr 1
    have h13 : (13 : ℤ) • Q = (12 : ℤ) • Q + Q := by
      calc (13 : ℤ) • Q = (12 + 1 : ℤ) • Q := by norm_num
        _ = (12 : ℤ) • Q + Q := by rw [add_zsmul, one_zsmul]
    rw [h13]; abel
  have htr : ∀ P : G, psi157 φ P + psi157d φ P = (25 : ℤ) • P := fun P => by
    unfold psi157 psi157d
    have h25 : (25 : ℤ) • P = (13 : ℤ) • P + (12 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h25]; abel
  have hnorm1 : ∀ P : G, psi157d φ (psi157 φ P) = (157 : ℤ) • P := fun P => by
    unfold psi157d psi157
    rw [map_add, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h157 : (157 : ℤ) • P = (156 : ℤ) • P + P := by
      calc (157 : ℤ) • P = (156 + 1 : ℤ) • P := by norm_num
        _ = (156 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h13 : (13 : ℤ) • φ P = (12 : ℤ) • φ P + φ P := by
      calc (13 : ℤ) • φ P = (12 + 1 : ℤ) • φ P := by norm_num
        _ = (12 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h157, h13]; abel
  have hnorm2 : ∀ P : G, psi157 φ (psi157d φ P) = (157 : ℤ) • P := fun P => by
    unfold psi157 psi157d
    rw [map_sub, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h157 : (157 : ℤ) • P = (156 : ℤ) • P + P := by
      calc (157 : ℤ) • P = (156 + 1 : ℤ) • P := by norm_num
        _ = (156 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h13 : (13 : ℤ) • φ P = (12 : ℤ) • φ P + φ P := by
      calc (13 : ℤ) • φ P = (12 + 1 : ℤ) • φ P := by norm_num
        _ = (12 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h157, h13]; abel
  have hdecomp : ∀ P : G, P = (44 : ℤ) • psi157d φ P + (44 : ℤ) • psi157 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (44 * 25 : ℤ) = 1 + 7 * 157 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h157G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi157 φ P = 0 → psi157 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h25P : (25 : ℤ) • P = psi157d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow25 : (e P Q) ^ (25 : ℤ) = 1 := by
      rw [← hsmulL 25 P Q, h25P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (25 * 44 - 157 * 7 : ℤ) := by norm_num
      _ = ((e P Q) ^ (25 : ℤ)) ^ (44 : ℤ) * (((e P Q) ^ (157 : ℤ)) ^ (7 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow25, h157e P Q]; simp
  have hiso2 : ∀ P Q : G, psi157d φ P = 0 → psi157d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h25P : (25 : ℤ) • P = psi157 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow25 : (e P Q) ^ (25 : ℤ) = 1 := by
      rw [← hsmulL 25 P Q, h25P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (25 * 44 - 157 * 7 : ℤ) := by norm_num
      _ = ((e P Q) ^ (25 : ℤ)) ^ (44 : ℤ) * (((e P Q) ^ (157 : ℤ)) ^ (7 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow25, h157e P Q]; simp
  have hker1 : ∀ P : G, psi157 φ ((44 : ℤ) • psi157d φ P) = 0 := fun P => by
    unfold psi157
    rw [map_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 44, mul_zsmul, ← zsmul_add]
    have : (13 : ℤ) • psi157d φ P + φ (psi157d φ P) = psi157 φ (psi157d φ P) := rfl
    rw [this, hnorm2 P, h157G P, zsmul_zero]
  have hker2 : ∀ P : G, psi157d φ ((44 : ℤ) • psi157 φ P) = 0 := fun P => by
    unfold psi157d
    rw [map_zsmul, ← mul_zsmul, mul_comm (12 : ℤ) 44, mul_zsmul, ← zsmul_sub]
    have : (12 : ℤ) • psi157 φ P - φ (psi157 φ P) = psi157d φ (psi157 φ P) := rfl
    rw [this, hnorm1 P, h157G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((44 : ℤ) • psi157d φ P) ((44 : ℤ) • psi157 φ Q) *
              e ((44 : ℤ) • psi157 φ P) ((44 : ℤ) • psi157d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      e P (φ P) = (e ((44 : ℤ) • psi157d φ P) ((44 : ℤ) • psi157 φ P)) ^ (25 : ℤ) := by
    intro P
    set P1 := (44 : ℤ) • psi157d φ P
    set P2 := (44 : ℤ) • psi157 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : φ P1 = (-13 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi157 at hk
      calc φ P1 = ((13 : ℤ) • P1 + φ P1) - (13 : ℤ) • P1 := by abel
        _ = 0 - (13 : ℤ) • P1 := by rw [hk]
        _ = (-13 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : φ P2 = (12 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi157d at hk
      calc φ P2 = (12 : ℤ) • P2 - ((12 : ℤ) • P2 - φ P2) := by abel
        _ = (12 : ℤ) • P2 - 0 := by rw [hk]
        _ = (12 : ℤ) • P2 := by abel
    have hphiP : φ P = (-13 : ℤ) • P1 + (12 : ℤ) • P2 := by
      conv_lhs => rw [hP_eq]
      rw [map_add, hP1, hP2]
    rw [hphiP]
    conv_lhs => rw [hP_eq]
    rw [haddL, haddR, haddR]
    simp only [hsmulR, hiso1 P1 P1 (hker1 P) (hker1 P), hiso2 P2 P2 (hker2 P) (hker2 P),
               one_zpow, one_mul, mul_one]
    rw [hskew P1 P2, inv_zpow, ← zpow_neg, ← zpow_add]
    congr 1
  refine ⟨fun P Q => ⟨hadj1 P Q, hadj2 P Q⟩, hiso1, hiso2, hsplit, hself, ?_⟩
  intro P hP
  rw [hself P]
  rcases hP with h1 | h2
  · rw [h1, zsmul_zero, he0R, one_zpow]
  · rw [h2, zsmul_zero, he0L, one_zpow]

end B60D_2
