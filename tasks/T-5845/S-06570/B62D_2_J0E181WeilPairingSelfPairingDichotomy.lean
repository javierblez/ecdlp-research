import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B62D_2

def psi181 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P + (4 : ℤ) • φ P

def psi181d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P - (4 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 181` (`[15 + 4ω]` / `[11 - 4ω]`, `7*26 - 181 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j0_e181_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0)
    (h181G : ∀ P : G, (181 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-Q - φ Q)) :
    (∀ P Q : G, e (psi181 φ P) Q = e P (psi181d φ Q) ∧ e (psi181d φ P) Q = e P (psi181 φ Q)) ∧
    (∀ P Q : G, psi181 φ P = 0 → psi181 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi181d φ P = 0 → psi181d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((7 : ℤ) • psi181d φ P) ((7 : ℤ) • psi181 φ Q) *
                        e ((7 : ℤ) • psi181 φ P) ((7 : ℤ) • psi181d φ Q)) ∧
    (∀ P : G, (e P (φ P)) ^ (4 : ℤ) = (e ((7 : ℤ) • psi181d φ P) ((7 : ℤ) • psi181 φ P)) ^ (26 : ℤ)) ∧
    (∀ P : G, (psi181 φ P = 0 ∨ psi181d φ P = 0) → (e P (φ P)) ^ (4 : ℤ) = 1) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h181e : ∀ P Q : G, (e P Q) ^ (181 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 181 P Q, h181G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi181 φ P) Q = e P (psi181d φ Q) := fun P Q => by
    unfold psi181 psi181d
    rw [haddL, hsmulL, hsmulL, hadj P Q, ← hsmulR, ← hsmulR, ← haddR]
    congr 1; simp only [zsmul_sub, zsmul_neg]
    have h15 : (15 : ℤ) • Q = (11 : ℤ) • Q + (4 : ℤ) • Q := by rw [← add_zsmul]; norm_num
    rw [h15]; abel
  have hadj2 : ∀ P Q : G, e (psi181d φ P) Q = e P (psi181 φ Q) := fun P Q => by
    unfold psi181 psi181d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-((4 : ℤ) • φ P)) Q = e P ((4 : ℤ) • Q + (4 : ℤ) • φ Q) := by
      rw [← neg_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_zsmul, zsmul_sub, zsmul_neg]; abel
    rw [hneg, ← hsmulR, ← haddR]
    congr 1
    have h15 : (15 : ℤ) • Q = (11 : ℤ) • Q + (4 : ℤ) • Q := by rw [← add_zsmul]; norm_num
    rw [h15]; abel
  have htr : ∀ P : G, psi181 φ P + psi181d φ P = (26 : ℤ) • P := fun P => by
    unfold psi181 psi181d
    have h26 : (26 : ℤ) • P = (15 : ℤ) • P + (11 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h26]; abel
  have hnorm1 : ∀ P : G, psi181d φ (psi181 φ P) = (181 : ℤ) • P := fun P => by
    unfold psi181d psi181
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h181 : (181 : ℤ) • P = (165 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (44 : ℤ) • φ P + (16 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h181, h60]; abel
  have hnorm2 : ∀ P : G, psi181 φ (psi181d φ P) = (181 : ℤ) • P := fun P => by
    unfold psi181 psi181d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h181 : (181 : ℤ) • P = (165 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (44 : ℤ) • φ P + (16 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h181, h60]; abel
  have hdecomp : ∀ P : G, P = (7 : ℤ) • psi181d φ P + (7 : ℤ) • psi181 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (7 * 26 : ℤ) = 1 + 1 * 181 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h181G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi181 φ P = 0 → psi181 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h26P : (26 : ℤ) • P = psi181d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow26 : (e P Q) ^ (26 : ℤ) = 1 := by
      rw [← hsmulL 26 P Q, h26P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (26 * 7 - 181 * 1 : ℤ) := by norm_num
      _ = ((e P Q) ^ (26 : ℤ)) ^ (7 : ℤ) * (((e P Q) ^ (181 : ℤ)) ^ (1 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow26, h181e P Q]; simp
  have hiso2 : ∀ P Q : G, psi181d φ P = 0 → psi181d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h26P : (26 : ℤ) • P = psi181 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow26 : (e P Q) ^ (26 : ℤ) = 1 := by
      rw [← hsmulL 26 P Q, h26P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (26 * 7 - 181 * 1 : ℤ) := by norm_num
      _ = ((e P Q) ^ (26 : ℤ)) ^ (7 : ℤ) * (((e P Q) ^ (181 : ℤ)) ^ (1 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow26, h181e P Q]; simp
  have hker1 : ∀ P : G, psi181 φ ((7 : ℤ) • psi181d φ P) = 0 := fun P => by
    unfold psi181
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 7, mul_comm (4 : ℤ) 7,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (15 : ℤ) • psi181d φ P + (4 : ℤ) • φ (psi181d φ P) = psi181 φ (psi181d φ P) := rfl
    rw [this, hnorm2 P, h181G P, zsmul_zero]
  have hker2 : ∀ P : G, psi181d φ ((7 : ℤ) • psi181 φ P) = 0 := fun P => by
    unfold psi181d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (11 : ℤ) 7, mul_comm (4 : ℤ) 7,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (11 : ℤ) • psi181 φ P - (4 : ℤ) • φ (psi181 φ P) = psi181d φ (psi181 φ P) := rfl
    rw [this, hnorm1 P, h181G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((7 : ℤ) • psi181d φ P) ((7 : ℤ) • psi181 φ Q) *
              e ((7 : ℤ) • psi181 φ P) ((7 : ℤ) • psi181d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      (e P (φ P)) ^ (4 : ℤ) = (e ((7 : ℤ) • psi181d φ P) ((7 : ℤ) • psi181 φ P)) ^ (26 : ℤ) := by
    intro P
    set P1 := (7 : ℤ) • psi181d φ P
    set P2 := (7 : ℤ) • psi181 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : (4 : ℤ) • φ P1 = (-15 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi181 at hk
      calc (4 : ℤ) • φ P1 = ((15 : ℤ) • P1 + (4 : ℤ) • φ P1) - (15 : ℤ) • P1 := by abel
        _ = 0 - (15 : ℤ) • P1 := by rw [hk]
        _ = (-15 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : (4 : ℤ) • φ P2 = (11 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi181d at hk
      calc (4 : ℤ) • φ P2 = (11 : ℤ) • P2 - ((11 : ℤ) • P2 - (4 : ℤ) • φ P2) := by abel
        _ = (11 : ℤ) • P2 - 0 := by rw [hk]
        _ = (11 : ℤ) • P2 := by abel
    have h4phiP : (4 : ℤ) • φ P = (-15 : ℤ) • P1 + (11 : ℤ) • P2 := by
      conv_lhs => rw [hP_eq]
      rw [map_add, zsmul_add, hP1, hP2]
    rw [← hsmulR 4 P (φ P), h4phiP]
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

end B62D_2
