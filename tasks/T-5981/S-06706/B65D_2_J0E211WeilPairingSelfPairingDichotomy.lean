import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B65D_2

def psi211 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P + φ P

def psi211d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P - φ P

/-- `j = 0` Split-Prime `l = 211` (`[15 + ω]` / `[14 - ω]`, `131*29 - 18*211 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j0_e211_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0)
    (h211G : ∀ P : G, (211 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-Q - φ Q)) :
    (∀ P Q : G, e (psi211 φ P) Q = e P (psi211d φ Q) ∧ e (psi211d φ P) Q = e P (psi211 φ Q)) ∧
    (∀ P Q : G, psi211 φ P = 0 → psi211 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi211d φ P = 0 → psi211d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((131 : ℤ) • psi211d φ P) ((131 : ℤ) • psi211 φ Q) *
                        e ((131 : ℤ) • psi211 φ P) ((131 : ℤ) • psi211d φ Q)) ∧
    (∀ P : G, e P (φ P) = (e ((131 : ℤ) • psi211d φ P) ((131 : ℤ) • psi211 φ P)) ^ (29 : ℤ)) ∧
    (∀ P : G, (psi211 φ P = 0 ∨ psi211d φ P = 0) → e P (φ P) = 1) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h211e : ∀ P Q : G, (e P Q) ^ (211 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 211 P Q, h211G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi211 φ P) Q = e P (psi211d φ Q) := fun P Q => by
    unfold psi211 psi211d
    rw [haddL, hsmulL, hadj P Q, ← hsmulR, ← haddR]
    congr 1
    have h15 : (15 : ℤ) • Q = (14 : ℤ) • Q + Q := by
      calc (15 : ℤ) • Q = (14 + 1 : ℤ) • Q := by norm_num
        _ = (14 : ℤ) • Q + Q := by rw [add_zsmul, one_zsmul]
    rw [h15]; abel
  have hadj2 : ∀ P Q : G, e (psi211d φ P) Q = e P (psi211 φ Q) := fun P Q => by
    unfold psi211 psi211d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-φ P) Q = e P (Q + φ Q) := by
      rw [← neg_one_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_one_zsmul]; abel
    rw [hneg, ← hsmulR, ← haddR]
    congr 1
    have h15 : (15 : ℤ) • Q = (14 : ℤ) • Q + Q := by
      calc (15 : ℤ) • Q = (14 + 1 : ℤ) • Q := by norm_num
        _ = (14 : ℤ) • Q + Q := by rw [add_zsmul, one_zsmul]
    rw [h15]; abel
  have htr : ∀ P : G, psi211 φ P + psi211d φ P = (29 : ℤ) • P := fun P => by
    unfold psi211 psi211d
    have h29 : (29 : ℤ) • P = (15 : ℤ) • P + (14 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h29]; abel
  have hnorm1 : ∀ P : G, psi211d φ (psi211 φ P) = (211 : ℤ) • P := fun P => by
    unfold psi211d psi211
    rw [map_add, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h211 : (211 : ℤ) • P = (210 : ℤ) • P + P := by
      calc (211 : ℤ) • P = (210 + 1 : ℤ) • P := by norm_num
        _ = (210 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h15 : (15 : ℤ) • φ P = (14 : ℤ) • φ P + φ P := by
      calc (15 : ℤ) • φ P = (14 + 1 : ℤ) • φ P := by norm_num
        _ = (14 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h211, h15]; abel
  have hnorm2 : ∀ P : G, psi211 φ (psi211d φ P) = (211 : ℤ) • P := fun P => by
    unfold psi211 psi211d
    rw [map_sub, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h211 : (211 : ℤ) • P = (210 : ℤ) • P + P := by
      calc (211 : ℤ) • P = (210 + 1 : ℤ) • P := by norm_num
        _ = (210 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h15 : (15 : ℤ) • φ P = (14 : ℤ) • φ P + φ P := by
      calc (15 : ℤ) • φ P = (14 + 1 : ℤ) • φ P := by norm_num
        _ = (14 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h211, h15]; abel
  have hdecomp : ∀ P : G, P = (131 : ℤ) • psi211d φ P + (131 : ℤ) • psi211 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (131 * 29 : ℤ) = 1 + 18 * 211 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h211G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi211 φ P = 0 → psi211 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h29P : (29 : ℤ) • P = psi211d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow29 : (e P Q) ^ (29 : ℤ) = 1 := by
      rw [← hsmulL 29 P Q, h29P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (29 * 131 - 211 * 18 : ℤ) := by norm_num
      _ = ((e P Q) ^ (29 : ℤ)) ^ (131 : ℤ) * (((e P Q) ^ (211 : ℤ)) ^ (18 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow29, h211e P Q]; simp
  have hiso2 : ∀ P Q : G, psi211d φ P = 0 → psi211d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h29P : (29 : ℤ) • P = psi211 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow29 : (e P Q) ^ (29 : ℤ) = 1 := by
      rw [← hsmulL 29 P Q, h29P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (29 * 131 - 211 * 18 : ℤ) := by norm_num
      _ = ((e P Q) ^ (29 : ℤ)) ^ (131 : ℤ) * (((e P Q) ^ (211 : ℤ)) ^ (18 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow29, h211e P Q]; simp
  have hker1 : ∀ P : G, psi211 φ ((131 : ℤ) • psi211d φ P) = 0 := fun P => by
    unfold psi211
    rw [map_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 131, mul_zsmul, ← zsmul_add]
    have : (15 : ℤ) • psi211d φ P + φ (psi211d φ P) = psi211 φ (psi211d φ P) := rfl
    rw [this, hnorm2 P, h211G P, zsmul_zero]
  have hker2 : ∀ P : G, psi211d φ ((131 : ℤ) • psi211 φ P) = 0 := fun P => by
    unfold psi211d
    rw [map_zsmul, ← mul_zsmul, mul_comm (14 : ℤ) 131, mul_zsmul, ← zsmul_sub]
    have : (14 : ℤ) • psi211 φ P - φ (psi211 φ P) = psi211d φ (psi211 φ P) := rfl
    rw [this, hnorm1 P, h211G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((131 : ℤ) • psi211d φ P) ((131 : ℤ) • psi211 φ Q) *
              e ((131 : ℤ) • psi211 φ P) ((131 : ℤ) • psi211d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      e P (φ P) = (e ((131 : ℤ) • psi211d φ P) ((131 : ℤ) • psi211 φ P)) ^ (29 : ℤ) := by
    intro P
    set P1 := (131 : ℤ) • psi211d φ P
    set P2 := (131 : ℤ) • psi211 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : φ P1 = (-15 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi211 at hk
      calc φ P1 = ((15 : ℤ) • P1 + φ P1) - (15 : ℤ) • P1 := by abel
        _ = 0 - (15 : ℤ) • P1 := by rw [hk]
        _ = (-15 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : φ P2 = (14 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi211d at hk
      calc φ P2 = (14 : ℤ) • P2 - ((14 : ℤ) • P2 - φ P2) := by abel
        _ = (14 : ℤ) • P2 - 0 := by rw [hk]
        _ = (14 : ℤ) • P2 := by abel
    have hphiP : φ P = (-15 : ℤ) • P1 + (14 : ℤ) • P2 := by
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

end B65D_2
