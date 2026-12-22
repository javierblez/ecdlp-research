import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B69A_2

def psi113 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P + (7 : ℤ) • φ P

def psi113d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (8 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 113` (`[8 + 7i]` / `[8 - 7i]`, `106*16 - 15*113 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j1728_e113_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P)
    (h113G : ∀ P : G, (113 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-φ Q)) :
    (∀ P Q : G, e (psi113 φ P) Q = e P (psi113d φ Q) ∧ e (psi113d φ P) Q = e P (psi113 φ Q)) ∧
    (∀ P Q : G, psi113 φ P = 0 → psi113 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi113d φ P = 0 → psi113d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((106 : ℤ) • psi113d φ P) ((106 : ℤ) • psi113 φ Q) *
                        e ((106 : ℤ) • psi113 φ P) ((106 : ℤ) • psi113d φ Q)) ∧
    (∀ P : G, (e P (φ P)) ^ (7 : ℤ) = (e ((106 : ℤ) • psi113d φ P) ((106 : ℤ) • psi113 φ P)) ^ (16 : ℤ)) ∧
    (∀ P : G, (psi113 φ P = 0 ∨ psi113d φ P = 0) → (e P (φ P)) ^ (7 : ℤ) = 1) := by
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h113e : ∀ P Q : G, (e P Q) ^ (113 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 113 P Q, h113G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi113 φ P) Q = e P (psi113d φ Q) := fun P Q => by
    unfold psi113 psi113d
    rw [haddL, hsmulL, hsmulL, hadj P Q, ← hsmulR, ← hsmulR, ← haddR]
    congr 1; simp only [zsmul_neg]; abel
  have hadj2 : ∀ P Q : G, e (psi113d φ P) Q = e P (psi113 φ Q) := fun P Q => by
    unfold psi113 psi113d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-((7 : ℤ) • φ P)) Q = e P ((7 : ℤ) • φ Q) := by
      rw [← neg_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_zsmul, zsmul_neg, neg_neg]
    rw [hneg, ← hsmulR, ← haddR]
  have htr : ∀ P : G, psi113 φ P + psi113d φ P = (16 : ℤ) • P := fun P => by
    unfold psi113 psi113d
    have h16 : (16 : ℤ) • P = (8 : ℤ) • P + (8 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h16]; abel
  have hnorm1 : ∀ P : G, psi113d φ (psi113 φ P) = (113 : ℤ) • P := fun P => by
    unfold psi113d psi113
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h113 : (113 : ℤ) • P = (64 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h113]; abel
  have hnorm2 : ∀ P : G, psi113 φ (psi113d φ P) = (113 : ℤ) • P := fun P => by
    unfold psi113 psi113d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h113 : (113 : ℤ) • P = (64 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h113]; abel
  have hdecomp : ∀ P : G, P = (106 : ℤ) • psi113d φ P + (106 : ℤ) • psi113 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (106 * 16 : ℤ) = 1 + 15 * 113 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h113G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi113 φ P = 0 → psi113 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h16P : (16 : ℤ) • P = psi113d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow16 : (e P Q) ^ (16 : ℤ) = 1 := by
      rw [← hsmulL 16 P Q, h16P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (16 * 106 - 113 * 15 : ℤ) := by norm_num
      _ = ((e P Q) ^ (16 : ℤ)) ^ (106 : ℤ) * (((e P Q) ^ (113 : ℤ)) ^ (15 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow16, h113e P Q]; simp
  have hiso2 : ∀ P Q : G, psi113d φ P = 0 → psi113d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h16P : (16 : ℤ) • P = psi113 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow16 : (e P Q) ^ (16 : ℤ) = 1 := by
      rw [← hsmulL 16 P Q, h16P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (16 * 106 - 113 * 15 : ℤ) := by norm_num
      _ = ((e P Q) ^ (16 : ℤ)) ^ (106 : ℤ) * (((e P Q) ^ (113 : ℤ)) ^ (15 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow16, h113e P Q]; simp
  have hker1 : ∀ P : G, psi113 φ ((106 : ℤ) • psi113d φ P) = 0 := fun P => by
    unfold psi113
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (8 : ℤ) 106, mul_comm (7 : ℤ) 106,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (8 : ℤ) • psi113d φ P + (7 : ℤ) • φ (psi113d φ P) = psi113 φ (psi113d φ P) := rfl
    rw [this, hnorm2 P, h113G P, zsmul_zero]
  have hker2 : ∀ P : G, psi113d φ ((106 : ℤ) • psi113 φ P) = 0 := fun P => by
    unfold psi113d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (8 : ℤ) 106, mul_comm (7 : ℤ) 106,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (8 : ℤ) • psi113 φ P - (7 : ℤ) • φ (psi113 φ P) = psi113d φ (psi113 φ P) := rfl
    rw [this, hnorm1 P, h113G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((106 : ℤ) • psi113d φ P) ((106 : ℤ) • psi113 φ Q) *
              e ((106 : ℤ) • psi113 φ P) ((106 : ℤ) • psi113d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      (e P (φ P)) ^ (7 : ℤ) = (e ((106 : ℤ) • psi113d φ P) ((106 : ℤ) • psi113 φ P)) ^ (16 : ℤ) := by
    intro P
    set P1 := (106 : ℤ) • psi113d φ P
    set P2 := (106 : ℤ) • psi113 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : (7 : ℤ) • φ P1 = (-8 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi113 at hk
      calc (7 : ℤ) • φ P1 = ((8 : ℤ) • P1 + (7 : ℤ) • φ P1) - (8 : ℤ) • P1 := by abel
        _ = 0 - (8 : ℤ) • P1 := by rw [hk]
        _ = (-8 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : (7 : ℤ) • φ P2 = (8 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi113d at hk
      calc (7 : ℤ) • φ P2 = (8 : ℤ) • P2 - ((8 : ℤ) • P2 - (7 : ℤ) • φ P2) := by abel
        _ = (8 : ℤ) • P2 - 0 := by rw [hk]
        _ = (8 : ℤ) • P2 := by abel
    have h7phiP : (7 : ℤ) • φ P = (-8 : ℤ) • P1 + (8 : ℤ) • P2 := by
      conv_lhs => rw [hP_eq]
      rw [map_add, zsmul_add, hP1, hP2]
    rw [← hsmulR 7 P (φ P), h7phiP]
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

end B69A_2
