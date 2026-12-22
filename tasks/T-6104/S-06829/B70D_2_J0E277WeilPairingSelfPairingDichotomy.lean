import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B70D_2

def psi277 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (7 : ℤ) • φ P

def psi277d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 277` (`[19 + 7ω]` / `[12 - 7ω]`, `143*31 - 16*277 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j0_e277_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0)
    (h277G : ∀ P : G, (277 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-Q - φ Q)) :
    (∀ P Q : G, e (psi277 φ P) Q = e P (psi277d φ Q) ∧ e (psi277d φ P) Q = e P (psi277 φ Q)) ∧
    (∀ P Q : G, psi277 φ P = 0 → psi277 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi277d φ P = 0 → psi277d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((143 : ℤ) • psi277d φ P) ((143 : ℤ) • psi277 φ Q) *
                        e ((143 : ℤ) • psi277 φ P) ((143 : ℤ) • psi277d φ Q)) ∧
    (∀ P : G, (e P (φ P)) ^ (7 : ℤ) = (e ((143 : ℤ) • psi277d φ P) ((143 : ℤ) • psi277 φ P)) ^ (31 : ℤ)) ∧
    (∀ P : G, (psi277 φ P = 0 ∨ psi277d φ P = 0) → (e P (φ P)) ^ (7 : ℤ) = 1) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h277e : ∀ P Q : G, (e P Q) ^ (277 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 277 P Q, h277G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi277 φ P) Q = e P (psi277d φ Q) := fun P Q => by
    unfold psi277 psi277d
    rw [haddL, hsmulL, hsmulL, hadj P Q, ← hsmulR, ← hsmulR, ← haddR]
    congr 1; simp only [zsmul_sub, zsmul_neg]
    have h19 : (19 : ℤ) • Q = (12 : ℤ) • Q + (7 : ℤ) • Q := by rw [← add_zsmul]; norm_num
    rw [h19]; abel
  have hadj2 : ∀ P Q : G, e (psi277d φ P) Q = e P (psi277 φ Q) := fun P Q => by
    unfold psi277 psi277d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-((7 : ℤ) • φ P)) Q = e P ((7 : ℤ) • Q + (7 : ℤ) • φ Q) := by
      rw [← neg_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_zsmul, zsmul_sub, zsmul_neg]; abel
    rw [hneg, ← hsmulR, ← haddR]
    congr 1
    have h19 : (19 : ℤ) • Q = (12 : ℤ) • Q + (7 : ℤ) • Q := by rw [← add_zsmul]; norm_num
    rw [h19]; abel
  have htr : ∀ P : G, psi277 φ P + psi277d φ P = (31 : ℤ) • P := fun P => by
    unfold psi277 psi277d
    have h31 : (31 : ℤ) • P = (19 : ℤ) • P + (12 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h31]; abel
  have hnorm1 : ∀ P : G, psi277d φ (psi277 φ P) = (277 : ℤ) • P := fun P => by
    unfold psi277d psi277
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h277 : (277 : ℤ) • P = (228 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h133 : (133 : ℤ) • φ P = (84 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h277, h133]; abel
  have hnorm2 : ∀ P : G, psi277 φ (psi277d φ P) = (277 : ℤ) • P := fun P => by
    unfold psi277 psi277d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h277 : (277 : ℤ) • P = (228 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h133 : (133 : ℤ) • φ P = (84 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h277, h133]; abel
  have hdecomp : ∀ P : G, P = (143 : ℤ) • psi277d φ P + (143 : ℤ) • psi277 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (143 * 31 : ℤ) = 1 + 16 * 277 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h277G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi277 φ P = 0 → psi277 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h31P : (31 : ℤ) • P = psi277d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow31 : (e P Q) ^ (31 : ℤ) = 1 := by
      rw [← hsmulL 31 P Q, h31P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (31 * 143 - 277 * 16 : ℤ) := by norm_num
      _ = ((e P Q) ^ (31 : ℤ)) ^ (143 : ℤ) * (((e P Q) ^ (277 : ℤ)) ^ (16 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow31, h277e P Q]; simp
  have hiso2 : ∀ P Q : G, psi277d φ P = 0 → psi277d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h31P : (31 : ℤ) • P = psi277 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow31 : (e P Q) ^ (31 : ℤ) = 1 := by
      rw [← hsmulL 31 P Q, h31P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (31 * 143 - 277 * 16 : ℤ) := by norm_num
      _ = ((e P Q) ^ (31 : ℤ)) ^ (143 : ℤ) * (((e P Q) ^ (277 : ℤ)) ^ (16 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow31, h277e P Q]; simp
  have hker1 : ∀ P : G, psi277 φ ((143 : ℤ) • psi277d φ P) = 0 := fun P => by
    unfold psi277
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 143, mul_comm (7 : ℤ) 143,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (19 : ℤ) • psi277d φ P + (7 : ℤ) • φ (psi277d φ P) = psi277 φ (psi277d φ P) := rfl
    rw [this, hnorm2 P, h277G P, zsmul_zero]
  have hker2 : ∀ P : G, psi277d φ ((143 : ℤ) • psi277 φ P) = 0 := fun P => by
    unfold psi277d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (12 : ℤ) 143, mul_comm (7 : ℤ) 143,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (12 : ℤ) • psi277 φ P - (7 : ℤ) • φ (psi277 φ P) = psi277d φ (psi277 φ P) := rfl
    rw [this, hnorm1 P, h277G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((143 : ℤ) • psi277d φ P) ((143 : ℤ) • psi277 φ Q) *
              e ((143 : ℤ) • psi277 φ P) ((143 : ℤ) • psi277d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      (e P (φ P)) ^ (7 : ℤ) = (e ((143 : ℤ) • psi277d φ P) ((143 : ℤ) • psi277 φ P)) ^ (31 : ℤ) := by
    intro P
    set P1 := (143 : ℤ) • psi277d φ P
    set P2 := (143 : ℤ) • psi277 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : (7 : ℤ) • φ P1 = (-19 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi277 at hk
      calc (7 : ℤ) • φ P1 = ((19 : ℤ) • P1 + (7 : ℤ) • φ P1) - (19 : ℤ) • P1 := by abel
        _ = 0 - (19 : ℤ) • P1 := by rw [hk]
        _ = (-19 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : (7 : ℤ) • φ P2 = (12 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi277d at hk
      calc (7 : ℤ) • φ P2 = (12 : ℤ) • P2 - ((12 : ℤ) • P2 - (7 : ℤ) • φ P2) := by abel
        _ = (12 : ℤ) • P2 - 0 := by rw [hk]
        _ = (12 : ℤ) • P2 := by abel
    have h7phiP : (7 : ℤ) • φ P = (-19 : ℤ) • P1 + (12 : ℤ) • P2 := by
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

end B70D_2
