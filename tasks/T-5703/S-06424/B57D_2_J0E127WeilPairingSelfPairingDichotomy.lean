import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B57D_2

def psi127 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + (6 : ℤ) • φ P

def psi127d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (7 : ℤ) • P - (6 : ℤ) • φ P

/-- `j = 0` Mersenne Split-Prime `l = 127` (`[13 + 6ω]` / `[7 - 6ω]`, `108*20 - 17*127 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j0_e127_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0)
    (h127G : ∀ P : G, (127 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-Q - φ Q)) :
    (∀ P Q : G, e (psi127 φ P) Q = e P (psi127d φ Q) ∧ e (psi127d φ P) Q = e P (psi127 φ Q)) ∧
    (∀ P Q : G, psi127 φ P = 0 → psi127 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi127d φ P = 0 → psi127d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((108 : ℤ) • psi127d φ P) ((108 : ℤ) • psi127 φ Q) *
                        e ((108 : ℤ) • psi127 φ P) ((108 : ℤ) • psi127d φ Q)) ∧
    (∀ P : G, (e P (φ P)) ^ (6 : ℤ) = (e ((108 : ℤ) • psi127d φ P) ((108 : ℤ) • psi127 φ P)) ^ (20 : ℤ)) ∧
    (∀ P : G, (psi127 φ P = 0 ∨ psi127d φ P = 0) → (e P (φ P)) ^ (6 : ℤ) = 1) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h127e : ∀ P Q : G, (e P Q) ^ (127 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 127 P Q, h127G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi127 φ P) Q = e P (psi127d φ Q) := fun P Q => by
    unfold psi127 psi127d
    rw [haddL, hsmulL, hsmulL, hadj P Q, ← hsmulR, ← hsmulR, ← haddR]
    congr 1; simp only [zsmul_sub, zsmul_neg]
    have h13 : (13 : ℤ) • Q = (7 : ℤ) • Q + (6 : ℤ) • Q := by rw [← add_zsmul]; norm_num
    rw [h13]; abel
  have hadj2 : ∀ P Q : G, e (psi127d φ P) Q = e P (psi127 φ Q) := fun P Q => by
    unfold psi127 psi127d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-((6 : ℤ) • φ P)) Q = e P ((6 : ℤ) • Q + (6 : ℤ) • φ Q) := by
      rw [← neg_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_zsmul, zsmul_sub, zsmul_neg]; abel
    rw [hneg, ← hsmulR, ← haddR]
    congr 1
    have h13 : (13 : ℤ) • Q = (7 : ℤ) • Q + (6 : ℤ) • Q := by rw [← add_zsmul]; norm_num
    rw [h13]; abel
  have htr : ∀ P : G, psi127 φ P + psi127d φ P = (20 : ℤ) • P := fun P => by
    unfold psi127 psi127d
    have h20 : (20 : ℤ) • P = (13 : ℤ) • P + (7 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h20]; abel
  have hnorm1 : ∀ P : G, psi127d φ (psi127 φ P) = (127 : ℤ) • P := fun P => by
    unfold psi127d psi127
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h127 : (127 : ℤ) • P = (91 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h78 : (78 : ℤ) • φ P = (42 : ℤ) • φ P + (36 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h127, h78]; abel
  have hnorm2 : ∀ P : G, psi127 φ (psi127d φ P) = (127 : ℤ) • P := fun P => by
    unfold psi127 psi127d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h127 : (127 : ℤ) • P = (91 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h78 : (78 : ℤ) • φ P = (42 : ℤ) • φ P + (36 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h127, h78]; abel
  have hdecomp : ∀ P : G, P = (108 : ℤ) • psi127d φ P + (108 : ℤ) • psi127 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (108 * 20 : ℤ) = 1 + 17 * 127 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h127G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi127 φ P = 0 → psi127 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h20P : (20 : ℤ) • P = psi127d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow20 : (e P Q) ^ (20 : ℤ) = 1 := by
      rw [← hsmulL 20 P Q, h20P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (20 * 108 - 127 * 17 : ℤ) := by norm_num
      _ = ((e P Q) ^ (20 : ℤ)) ^ (108 : ℤ) * (((e P Q) ^ (127 : ℤ)) ^ (17 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow20, h127e P Q]; simp
  have hiso2 : ∀ P Q : G, psi127d φ P = 0 → psi127d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h20P : (20 : ℤ) • P = psi127 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow20 : (e P Q) ^ (20 : ℤ) = 1 := by
      rw [← hsmulL 20 P Q, h20P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (20 * 108 - 127 * 17 : ℤ) := by norm_num
      _ = ((e P Q) ^ (20 : ℤ)) ^ (108 : ℤ) * (((e P Q) ^ (127 : ℤ)) ^ (17 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow20, h127e P Q]; simp
  have hker1 : ∀ P : G, psi127 φ ((108 : ℤ) • psi127d φ P) = 0 := fun P => by
    unfold psi127
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 108, mul_comm (6 : ℤ) 108,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (13 : ℤ) • psi127d φ P + (6 : ℤ) • φ (psi127d φ P) = psi127 φ (psi127d φ P) := rfl
    rw [this, hnorm2 P, h127G P, zsmul_zero]
  have hker2 : ∀ P : G, psi127d φ ((108 : ℤ) • psi127 φ P) = 0 := fun P => by
    unfold psi127d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (7 : ℤ) 108, mul_comm (6 : ℤ) 108,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (7 : ℤ) • psi127 φ P - (6 : ℤ) • φ (psi127 φ P) = psi127d φ (psi127 φ P) := rfl
    rw [this, hnorm1 P, h127G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((108 : ℤ) • psi127d φ P) ((108 : ℤ) • psi127 φ Q) *
              e ((108 : ℤ) • psi127 φ P) ((108 : ℤ) • psi127d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      (e P (φ P)) ^ (6 : ℤ) = (e ((108 : ℤ) • psi127d φ P) ((108 : ℤ) • psi127 φ P)) ^ (20 : ℤ) := by
    intro P
    set P1 := (108 : ℤ) • psi127d φ P
    set P2 := (108 : ℤ) • psi127 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : (6 : ℤ) • φ P1 = (-13 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi127 at hk
      calc (6 : ℤ) • φ P1 = ((13 : ℤ) • P1 + (6 : ℤ) • φ P1) - (13 : ℤ) • P1 := by abel
        _ = 0 - (13 : ℤ) • P1 := by rw [hk]
        _ = (-13 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : (6 : ℤ) • φ P2 = (7 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi127d at hk
      calc (6 : ℤ) • φ P2 = (7 : ℤ) • P2 - ((7 : ℤ) • P2 - (6 : ℤ) • φ P2) := by abel
        _ = (7 : ℤ) • P2 - 0 := by rw [hk]
        _ = (7 : ℤ) • P2 := by abel
    have h6phiP : (6 : ℤ) • φ P = (-13 : ℤ) • P1 + (7 : ℤ) • P2 := by
      conv_lhs => rw [hP_eq]
      rw [map_add, zsmul_add, hP1, hP2]
    rw [← hsmulR 6 P (φ P), h6phiP]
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

end B57D_2
