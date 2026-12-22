import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B67A_2

def psi101 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P + φ P

def psi101d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P - φ P

/-- `j = 1728` Split-Prime `l = 101` (`[10 + i]` / `[10 - i]`, `96*20 - 19*101 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j1728_e101_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P)
    (h101G : ∀ P : G, (101 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-φ Q)) :
    (∀ P Q : G, e (psi101 φ P) Q = e P (psi101d φ Q) ∧ e (psi101d φ P) Q = e P (psi101 φ Q)) ∧
    (∀ P Q : G, psi101 φ P = 0 → psi101 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi101d φ P = 0 → psi101d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((96 : ℤ) • psi101d φ P) ((96 : ℤ) • psi101 φ Q) *
                        e ((96 : ℤ) • psi101 φ P) ((96 : ℤ) • psi101d φ Q)) ∧
    (∀ P : G, e P (φ P) = (e ((96 : ℤ) • psi101d φ P) ((96 : ℤ) • psi101 φ P)) ^ (20 : ℤ)) ∧
    (∀ P : G, (psi101 φ P = 0 ∨ psi101d φ P = 0) → e P (φ P) = 1) := by
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h101e : ∀ P Q : G, (e P Q) ^ (101 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 101 P Q, h101G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi101 φ P) Q = e P (psi101d φ Q) := fun P Q => by
    unfold psi101 psi101d
    rw [haddL, hsmulL, hadj P Q, ← hsmulR, ← haddR]
    congr 1; abel
  have hadj2 : ∀ P Q : G, e (psi101d φ P) Q = e P (psi101 φ Q) := fun P Q => by
    unfold psi101 psi101d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-φ P) Q = e P (φ Q) := by
      rw [← neg_one_zsmul, hsmulL, hadj P Q, ← hsmulR, neg_one_zsmul, neg_neg]
    rw [hneg, ← hsmulR, ← haddR]
  have htr : ∀ P : G, psi101 φ P + psi101d φ P = (20 : ℤ) • P := fun P => by
    unfold psi101 psi101d
    have h20 : (20 : ℤ) • P = (10 : ℤ) • P + (10 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h20]; abel
  have hnorm1 : ∀ P : G, psi101d φ (psi101 φ P) = (101 : ℤ) • P := fun P => by
    unfold psi101d psi101
    rw [map_add, map_zsmul, hcm P]
    simp only [zsmul_add, ← mul_zsmul]
    have h101 : (101 : ℤ) • P = (100 : ℤ) • P + P := by
      calc (101 : ℤ) • P = (100 + 1 : ℤ) • P := by norm_num
        _ = (100 : ℤ) • P + (1 : ℤ) • P := add_zsmul P 100 1
        _ = (100 : ℤ) • P + P := by rw [one_zsmul]
    norm_num; rw [h101]; abel
  have hnorm2 : ∀ P : G, psi101 φ (psi101d φ P) = (101 : ℤ) • P := fun P => by
    unfold psi101 psi101d
    rw [map_sub, map_zsmul, hcm P]
    simp only [zsmul_sub, ← mul_zsmul]
    have h101 : (101 : ℤ) • P = (100 : ℤ) • P + P := by
      calc (101 : ℤ) • P = (100 + 1 : ℤ) • P := by norm_num
        _ = (100 : ℤ) • P + (1 : ℤ) • P := add_zsmul P 100 1
        _ = (100 : ℤ) • P + P := by rw [one_zsmul]
    norm_num; rw [h101]; abel
  have hdecomp : ∀ P : G, P = (96 : ℤ) • psi101d φ P + (96 : ℤ) • psi101 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (96 * 20 : ℤ) = 1 + 19 * 101 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h101G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi101 φ P = 0 → psi101 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h20P : (20 : ℤ) • P = psi101d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow20 : (e P Q) ^ (20 : ℤ) = 1 := by
      rw [← hsmulL 20 P Q, h20P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (20 * 96 - 101 * 19 : ℤ) := by norm_num
      _ = ((e P Q) ^ (20 : ℤ)) ^ (96 : ℤ) * (((e P Q) ^ (101 : ℤ)) ^ (19 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow20, h101e P Q]; simp
  have hiso2 : ∀ P Q : G, psi101d φ P = 0 → psi101d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h20P : (20 : ℤ) • P = psi101 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow20 : (e P Q) ^ (20 : ℤ) = 1 := by
      rw [← hsmulL 20 P Q, h20P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (20 * 96 - 101 * 19 : ℤ) := by norm_num
      _ = ((e P Q) ^ (20 : ℤ)) ^ (96 : ℤ) * (((e P Q) ^ (101 : ℤ)) ^ (19 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow20, h101e P Q]; simp
  have hker1 : ∀ P : G, psi101 φ ((96 : ℤ) • psi101d φ P) = 0 := fun P => by
    unfold psi101
    rw [map_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 96, mul_zsmul, ← zsmul_add]
    have : (10 : ℤ) • psi101d φ P + φ (psi101d φ P) = psi101 φ (psi101d φ P) := rfl
    rw [this, hnorm2 P, h101G P, zsmul_zero]
  have hker2 : ∀ P : G, psi101d φ ((96 : ℤ) • psi101 φ P) = 0 := fun P => by
    unfold psi101d
    rw [map_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 96, mul_zsmul, ← zsmul_sub]
    have : (10 : ℤ) • psi101 φ P - φ (psi101 φ P) = psi101d φ (psi101 φ P) := rfl
    rw [this, hnorm1 P, h101G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((96 : ℤ) • psi101d φ P) ((96 : ℤ) • psi101 φ Q) *
              e ((96 : ℤ) • psi101 φ P) ((96 : ℤ) • psi101d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      e P (φ P) = (e ((96 : ℤ) • psi101d φ P) ((96 : ℤ) • psi101 φ P)) ^ (20 : ℤ) := by
    intro P
    set P1 := (96 : ℤ) • psi101d φ P
    set P2 := (96 : ℤ) • psi101 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : φ P1 = (-10 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi101 at hk
      calc φ P1 = ((10 : ℤ) • P1 + φ P1) - (10 : ℤ) • P1 := by abel
        _ = 0 - (10 : ℤ) • P1 := by rw [hk]
        _ = (-10 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : φ P2 = (10 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi101d at hk
      calc φ P2 = (10 : ℤ) • P2 - ((10 : ℤ) • P2 - φ P2) := by abel
        _ = (10 : ℤ) • P2 - 0 := by rw [hk]
        _ = (10 : ℤ) • P2 := by abel
    have hphiP : φ P = (-10 : ℤ) • P1 + (10 : ℤ) • P2 := by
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

end B67A_2
