import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B57A_2

def psi13 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (3 : ℤ) • P + (2 : ℤ) • φ P

def psi13d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (3 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 13` (`[3 + 2i]` / `[3 - 2i]`, `11*6 - 5*13 = 1`) Symplectic Weil Pairing Theorem:
    Rosati Adjointness, Lagrangian Isotropy, Cross-Pairing Splitting & Self-Pairing Dichotomy. -/
theorem j1728_e13_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P)
    (h13G : ∀ P : G, (13 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-φ Q)) :
    (∀ P Q : G, e (psi13 φ P) Q = e P (psi13d φ Q) ∧ e (psi13d φ P) Q = e P (psi13 φ Q)) ∧
    (∀ P Q : G, psi13 φ P = 0 → psi13 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi13d φ P = 0 → psi13d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((11 : ℤ) • psi13d φ P) ((11 : ℤ) • psi13 φ Q) *
                        e ((11 : ℤ) • psi13 φ P) ((11 : ℤ) • psi13d φ Q)) ∧
    (∀ P : G, (e P (φ P)) ^ (2 : ℤ) = (e ((11 : ℤ) • psi13d φ P) ((11 : ℤ) • psi13 φ P)) ^ (6 : ℤ)) ∧
    (∀ P : G, (psi13 φ P = 0 ∨ psi13d φ P = 0) → (e P (φ P)) ^ (2 : ℤ) = 1) := by
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h13e : ∀ P Q : G, (e P Q) ^ (13 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 13 P Q, h13G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi13 φ P) Q = e P (psi13d φ Q) := fun P Q => by
    unfold psi13 psi13d
    rw [haddL, hsmulL, hsmulL, hadj P Q, ← hsmulR, ← hsmulR, ← haddR]
    congr 1; simp only [zsmul_neg]; abel
  have hadj2 : ∀ P Q : G, e (psi13d φ P) Q = e P (psi13 φ Q) := fun P Q => by
    unfold psi13 psi13d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-((2 : ℤ) • φ P)) Q = e P ((2 : ℤ) • φ Q) := by
      rw [← neg_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_zsmul, zsmul_neg, neg_neg]
    rw [hneg, ← hsmulR, ← haddR]
  have htr : ∀ P : G, psi13 φ P + psi13d φ P = (6 : ℤ) • P := fun P => by
    unfold psi13 psi13d
    have h6 : (6 : ℤ) • P = (3 : ℤ) • P + (3 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h6]; abel
  have hnorm1 : ∀ P : G, psi13d φ (psi13 φ P) = (13 : ℤ) • P := fun P => by
    unfold psi13d psi13
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h13 : (13 : ℤ) • P = (9 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h13]; abel
  have hnorm2 : ∀ P : G, psi13 φ (psi13d φ P) = (13 : ℤ) • P := fun P => by
    unfold psi13 psi13d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h13 : (13 : ℤ) • P = (9 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h13]; abel
  have hdecomp : ∀ P : G, P = (11 : ℤ) • psi13d φ P + (11 : ℤ) • psi13 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (11 * 6 : ℤ) = 1 + 5 * 13 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h13G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi13 φ P = 0 → psi13 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h6P : (6 : ℤ) • P = psi13d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow6 : (e P Q) ^ (6 : ℤ) = 1 := by
      rw [← hsmulL 6 P Q, h6P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (6 * 11 - 13 * 5 : ℤ) := by norm_num
      _ = ((e P Q) ^ (6 : ℤ)) ^ (11 : ℤ) * (((e P Q) ^ (13 : ℤ)) ^ (5 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow6, h13e P Q]; simp
  have hiso2 : ∀ P Q : G, psi13d φ P = 0 → psi13d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h6P : (6 : ℤ) • P = psi13 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow6 : (e P Q) ^ (6 : ℤ) = 1 := by
      rw [← hsmulL 6 P Q, h6P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (6 * 11 - 13 * 5 : ℤ) := by norm_num
      _ = ((e P Q) ^ (6 : ℤ)) ^ (11 : ℤ) * (((e P Q) ^ (13 : ℤ)) ^ (5 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow6, h13e P Q]; simp
  have hker1 : ∀ P : G, psi13 φ ((11 : ℤ) • psi13d φ P) = 0 := fun P => by
    unfold psi13
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (3 : ℤ) 11, mul_comm (2 : ℤ) 11,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (3 : ℤ) • psi13d φ P + (2 : ℤ) • φ (psi13d φ P) = psi13 φ (psi13d φ P) := rfl
    rw [this, hnorm2 P, h13G P, zsmul_zero]
  have hker2 : ∀ P : G, psi13d φ ((11 : ℤ) • psi13 φ P) = 0 := fun P => by
    unfold psi13d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (3 : ℤ) 11, mul_comm (2 : ℤ) 11,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (3 : ℤ) • psi13 φ P - (2 : ℤ) • φ (psi13 φ P) = psi13d φ (psi13 φ P) := rfl
    rw [this, hnorm1 P, h13G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((11 : ℤ) • psi13d φ P) ((11 : ℤ) • psi13 φ Q) *
              e ((11 : ℤ) • psi13 φ P) ((11 : ℤ) • psi13d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      (e P (φ P)) ^ (2 : ℤ) = (e ((11 : ℤ) • psi13d φ P) ((11 : ℤ) • psi13 φ P)) ^ (6 : ℤ) := by
    intro P
    set P1 := (11 : ℤ) • psi13d φ P
    set P2 := (11 : ℤ) • psi13 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : (2 : ℤ) • φ P1 = (-3 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi13 at hk
      calc (2 : ℤ) • φ P1 = ((3 : ℤ) • P1 + (2 : ℤ) • φ P1) - (3 : ℤ) • P1 := by abel
        _ = 0 - (3 : ℤ) • P1 := by rw [hk]
        _ = (-3 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : (2 : ℤ) • φ P2 = (3 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi13d at hk
      calc (2 : ℤ) • φ P2 = (3 : ℤ) • P2 - ((3 : ℤ) • P2 - (2 : ℤ) • φ P2) := by abel
        _ = (3 : ℤ) • P2 - 0 := by rw [hk]
        _ = (3 : ℤ) • P2 := by abel
    have h2phiP : (2 : ℤ) • φ P = (-3 : ℤ) • P1 + (3 : ℤ) • P2 := by
      conv_lhs => rw [hP_eq]
      rw [map_add, zsmul_add, hP1, hP2]
    rw [← hsmulR 2 P (φ P), h2phiP]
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

end B57A_2
