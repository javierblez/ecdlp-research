import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B56D_2

def psi109 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P + (5 : ℤ) • φ P

def psi109d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (7 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 109` (`[12 + 5ω]` / `[7 - 5ω]`, `23*19 - 4*109 = 1`) Symplectic Weil Pairing Theorem:
    Rosati Adjointness, Lagrangian Isotropy, Cross-Pairing Splitting & Self-Pairing Dichotomy. -/
theorem j0_e109_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0)
    (h109G : ∀ P : G, (109 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-Q - φ Q)) :
    (∀ P Q : G, e (psi109 φ P) Q = e P (psi109d φ Q) ∧ e (psi109d φ P) Q = e P (psi109 φ Q)) ∧
    (∀ P Q : G, psi109 φ P = 0 → psi109 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi109d φ P = 0 → psi109d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((23 : ℤ) • psi109d φ P) ((23 : ℤ) • psi109 φ Q) *
                        e ((23 : ℤ) • psi109 φ P) ((23 : ℤ) • psi109d φ Q)) ∧
    (∀ P : G, (e P (φ P)) ^ (5 : ℤ) = (e ((23 : ℤ) • psi109d φ P) ((23 : ℤ) • psi109 φ P)) ^ (19 : ℤ)) ∧
    (∀ P : G, (psi109 φ P = 0 ∨ psi109d φ P = 0) → (e P (φ P)) ^ (5 : ℤ) = 1) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h109e : ∀ P Q : G, (e P Q) ^ (109 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 109 P Q, h109G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi109 φ P) Q = e P (psi109d φ Q) := fun P Q => by
    unfold psi109 psi109d
    rw [haddL, hsmulL, hsmulL, hadj P Q, ← hsmulR, ← hsmulR, ← haddR]
    congr 1; simp only [zsmul_sub, zsmul_neg]
    have h12 : (12 : ℤ) • Q = (7 : ℤ) • Q + (5 : ℤ) • Q := by rw [← add_zsmul]; norm_num
    rw [h12]; abel
  have hadj2 : ∀ P Q : G, e (psi109d φ P) Q = e P (psi109 φ Q) := fun P Q => by
    unfold psi109 psi109d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-((5 : ℤ) • φ P)) Q = e P ((5 : ℤ) • Q + (5 : ℤ) • φ Q) := by
      rw [← neg_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_zsmul, zsmul_sub, zsmul_neg]; abel
    rw [hneg, ← hsmulR, ← haddR]
    congr 1
    have h12 : (12 : ℤ) • Q = (7 : ℤ) • Q + (5 : ℤ) • Q := by rw [← add_zsmul]; norm_num
    rw [h12]; abel
  have htr : ∀ P : G, psi109 φ P + psi109d φ P = (19 : ℤ) • P := fun P => by
    unfold psi109 psi109d
    have h19 : (19 : ℤ) • P = (12 : ℤ) • P + (7 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h19]; abel
  have hnorm1 : ∀ P : G, psi109d φ (psi109 φ P) = (109 : ℤ) • P := fun P => by
    unfold psi109d psi109
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h109 : (109 : ℤ) • P = (84 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (35 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h109, h60]; abel
  have hnorm2 : ∀ P : G, psi109 φ (psi109d φ P) = (109 : ℤ) • P := fun P => by
    unfold psi109 psi109d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h109 : (109 : ℤ) • P = (84 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (35 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h109, h60]; abel
  have hdecomp : ∀ P : G, P = (23 : ℤ) • psi109d φ P + (23 : ℤ) • psi109 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (23 * 19 : ℤ) = 1 + 4 * 109 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h109G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi109 φ P = 0 → psi109 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h19P : (19 : ℤ) • P = psi109d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow19 : (e P Q) ^ (19 : ℤ) = 1 := by
      rw [← hsmulL 19 P Q, h19P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (19 * 23 - 109 * 4 : ℤ) := by norm_num
      _ = ((e P Q) ^ (19 : ℤ)) ^ (23 : ℤ) * (((e P Q) ^ (109 : ℤ)) ^ (4 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow19, h109e P Q]; simp
  have hiso2 : ∀ P Q : G, psi109d φ P = 0 → psi109d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h19P : (19 : ℤ) • P = psi109 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow19 : (e P Q) ^ (19 : ℤ) = 1 := by
      rw [← hsmulL 19 P Q, h19P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (19 * 23 - 109 * 4 : ℤ) := by norm_num
      _ = ((e P Q) ^ (19 : ℤ)) ^ (23 : ℤ) * (((e P Q) ^ (109 : ℤ)) ^ (4 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow19, h109e P Q]; simp
  have hker1 : ∀ P : G, psi109 φ ((23 : ℤ) • psi109d φ P) = 0 := fun P => by
    unfold psi109
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (12 : ℤ) 23, mul_comm (5 : ℤ) 23,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (12 : ℤ) • psi109d φ P + (5 : ℤ) • φ (psi109d φ P) = psi109 φ (psi109d φ P) := rfl
    rw [this, hnorm2 P, h109G P, zsmul_zero]
  have hker2 : ∀ P : G, psi109d φ ((23 : ℤ) • psi109 φ P) = 0 := fun P => by
    unfold psi109d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (7 : ℤ) 23, mul_comm (5 : ℤ) 23,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (7 : ℤ) • psi109 φ P - (5 : ℤ) • φ (psi109 φ P) = psi109d φ (psi109 φ P) := rfl
    rw [this, hnorm1 P, h109G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((23 : ℤ) • psi109d φ P) ((23 : ℤ) • psi109 φ Q) *
              e ((23 : ℤ) • psi109 φ P) ((23 : ℤ) • psi109d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      (e P (φ P)) ^ (5 : ℤ) = (e ((23 : ℤ) • psi109d φ P) ((23 : ℤ) • psi109 φ P)) ^ (19 : ℤ) := by
    intro P
    set P1 := (23 : ℤ) • psi109d φ P
    set P2 := (23 : ℤ) • psi109 φ P
    have hP1 : (5 : ℤ) • φ P1 = (-12 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi109 at hk
      calc (5 : ℤ) • φ P1 = ((12 : ℤ) • P1 + (5 : ℤ) • φ P1) - (12 : ℤ) • P1 := by abel
        _ = 0 - (12 : ℤ) • P1 := by rw [hk]
        _ = (-12 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : (5 : ℤ) • φ P2 = (7 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi109d at hk
      calc (5 : ℤ) • φ P2 = (7 : ℤ) • P2 - ((7 : ℤ) • P2 - (5 : ℤ) • φ P2) := by abel
        _ = (7 : ℤ) • P2 - 0 := by rw [hk]
        _ = (7 : ℤ) • P2 := by abel
    have h5phiP : (5 : ℤ) • φ P = (-12 : ℤ) • P1 + (7 : ℤ) • P2 := by
      conv_lhs => rw [hdecomp P]
      rw [map_add, zsmul_add, hP1, hP2]
    have hP_eq : P = P1 + P2 := hdecomp P
    rw [← hsmulR 5 P (φ P), h5phiP]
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

end B56D_2
