import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B83A_2

def psi281 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P + (5 : ℤ) • φ P

def psi281d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 281` (`[16 + 5i]` / `[16 - 5i]`, `202*32 - 23*281 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j1728_e281_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P)
    (h281G : ∀ P : G, (281 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-φ Q)) :
    (∀ P Q : G, e (psi281 φ P) Q = e P (psi281d φ Q) ∧ e (psi281d φ P) Q = e P (psi281 φ Q)) ∧
    (∀ P Q : G, psi281 φ P = 0 → psi281 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi281d φ P = 0 → psi281d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((202 : ℤ) • psi281d φ P) ((202 : ℤ) • psi281 φ Q) *
                        e ((202 : ℤ) • psi281 φ P) ((202 : ℤ) • psi281d φ Q)) ∧
    (∀ P : G, (e P (φ P)) ^ (5 : ℤ) = (e ((202 : ℤ) • psi281d φ P) ((202 : ℤ) • psi281 φ P)) ^ (32 : ℤ)) ∧
    (∀ P : G, (psi281 φ P = 0 ∨ psi281d φ P = 0) → (e P (φ P)) ^ (5 : ℤ) = 1) := by
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by have h := hsmulR 0 P 0; simpa using h
  have h281e : ∀ P Q : G, (e P Q) ^ (281 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 281 P Q, h281G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi281 φ P) Q = e P (psi281d φ Q) := fun P Q => by
    unfold psi281 psi281d
    rw [haddL, hsmulL, hsmulL, hadj P Q, ← hsmulR, ← hsmulR, ← haddR]
    congr 1; simp only [zsmul_neg]; abel
  have hadj2 : ∀ P Q : G, e (psi281d φ P) Q = e P (psi281 φ Q) := fun P Q => by
    unfold psi281 psi281d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-(((5 : ℤ) • φ P))) Q = e P ((5 : ℤ) • φ Q) := by
      rw [← neg_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_zsmul, zsmul_neg, neg_neg]
    rw [hneg, ← hsmulR, ← haddR]
  have htr : ∀ P : G, psi281 φ P + psi281d φ P = (32 : ℤ) • P := fun P => by
    unfold psi281 psi281d
    have htr_eq : (32 : ℤ) • P = (16 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi281d φ (psi281 φ P) = (281 : ℤ) • P := fun P => by
    unfold psi281d psi281
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (281 : ℤ) • P = (256 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi281 φ (psi281d φ P) = (281 : ℤ) • P := fun P => by
    unfold psi281 psi281d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (281 : ℤ) • P = (256 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hdecomp : ∀ P : G, P = (202 : ℤ) • psi281d φ P + (202 : ℤ) • psi281 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (202 * 32 : ℤ) = 1 + 23 * 281 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h281G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi281 φ P = 0 → psi281 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have htrP : (32 : ℤ) • P = psi281d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow : (e P Q) ^ (32 : ℤ) = 1 := by
      rw [← hsmulL 32 P Q, htrP, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (32 * 202 - 281 * 23 : ℤ) := by norm_num
      _ = ((e P Q) ^ (32 : ℤ)) ^ (202 : ℤ) * (((e P Q) ^ (281 : ℤ)) ^ (23 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow, h281e P Q]; simp
  have hiso2 : ∀ P Q : G, psi281d φ P = 0 → psi281d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have htrP : (32 : ℤ) • P = psi281 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow : (e P Q) ^ (32 : ℤ) = 1 := by
      rw [← hsmulL 32 P Q, htrP, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (32 * 202 - 281 * 23 : ℤ) := by norm_num
      _ = ((e P Q) ^ (32 : ℤ)) ^ (202 : ℤ) * (((e P Q) ^ (281 : ℤ)) ^ (23 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow, h281e P Q]; simp
  have hker1 : ∀ P : G, psi281 φ ((202 : ℤ) • psi281d φ P) = 0 := fun P => by
    unfold psi281
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 202, mul_comm (5 : ℤ) 202,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (16 : ℤ) • psi281d φ P + (5 : ℤ) • φ (psi281d φ P) = psi281 φ (psi281d φ P) := rfl
    rw [this, hnorm2 P, h281G P, zsmul_zero]
  have hker2 : ∀ P : G, psi281d φ ((202 : ℤ) • psi281 φ P) = 0 := fun P => by
    unfold psi281d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 202, mul_comm (5 : ℤ) 202,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (16 : ℤ) • psi281 φ P - (5 : ℤ) • φ (psi281 φ P) = psi281d φ (psi281 φ P) := rfl
    rw [this, hnorm1 P, h281G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((202 : ℤ) • psi281d φ P) ((202 : ℤ) • psi281 φ Q) *
              e ((202 : ℤ) • psi281 φ P) ((202 : ℤ) • psi281d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      (e P (φ P)) ^ (5 : ℤ) = (e ((202 : ℤ) • psi281d φ P) ((202 : ℤ) • psi281 φ P)) ^ (32 : ℤ) := by
    intro P
    set P1 := (202 : ℤ) • psi281d φ P
    set P2 := (202 : ℤ) • psi281 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : (5 : ℤ) • φ P1 = (-16 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi281 at hk
      calc (5 : ℤ) • φ P1 = ((16 : ℤ) • P1 + (5 : ℤ) • φ P1) - (16 : ℤ) • P1 := by abel
        _ = 0 - (16 : ℤ) • P1 := by rw [hk]
        _ = (-16 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : (5 : ℤ) • φ P2 = (16 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi281d at hk
      calc (5 : ℤ) • φ P2 = (16 : ℤ) • P2 - ((16 : ℤ) • P2 - (5 : ℤ) • φ P2) := by abel
        _ = (16 : ℤ) • P2 - 0 := by rw [hk]
        _ = (16 : ℤ) • P2 := by abel
    have hbphiP : (5 : ℤ) • φ P = (-16 : ℤ) • P1 + (16 : ℤ) • P2 := by
      conv_lhs => rw [hP_eq]
      rw [map_add, zsmul_add, hP1, hP2]
    rw [← hsmulR 5 P (φ P), hbphiP]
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

end B83A_2
