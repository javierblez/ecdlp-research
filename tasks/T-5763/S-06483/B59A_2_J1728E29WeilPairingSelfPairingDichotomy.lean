import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B59A_2

def psi29 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (5 : ℤ) • P + (2 : ℤ) • φ P

def psi29d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (5 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 29` (`[5 + 2i]` / `[5 - 2i]`, `3*10 - 29 = 1`) Symplectic Weil Pairing Theorem:
    Rosati Adjointness, Lagrangian Isotropy, Cross-Pairing Splitting & Self-Pairing Dichotomy. -/
theorem j1728_e29_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P)
    (h29G : ∀ P : G, (29 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-φ Q)) :
    (∀ P Q : G, e (psi29 φ P) Q = e P (psi29d φ Q) ∧ e (psi29d φ P) Q = e P (psi29 φ Q)) ∧
    (∀ P Q : G, psi29 φ P = 0 → psi29 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi29d φ P = 0 → psi29d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((3 : ℤ) • psi29d φ P) ((3 : ℤ) • psi29 φ Q) *
                        e ((3 : ℤ) • psi29 φ P) ((3 : ℤ) • psi29d φ Q)) ∧
    (∀ P : G, (e P (φ P)) ^ (2 : ℤ) = (e ((3 : ℤ) • psi29d φ P) ((3 : ℤ) • psi29 φ P)) ^ (10 : ℤ)) ∧
    (∀ P : G, (psi29 φ P = 0 ∨ psi29d φ P = 0) → (e P (φ P)) ^ (2 : ℤ) = 1) := by
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h29e : ∀ P Q : G, (e P Q) ^ (29 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 29 P Q, h29G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi29 φ P) Q = e P (psi29d φ Q) := fun P Q => by
    unfold psi29 psi29d
    rw [haddL, hsmulL, hsmulL, hadj P Q, ← hsmulR, ← hsmulR, ← haddR]
    congr 1; simp only [zsmul_neg]; abel
  have hadj2 : ∀ P Q : G, e (psi29d φ P) Q = e P (psi29 φ Q) := fun P Q => by
    unfold psi29 psi29d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-((2 : ℤ) • φ P)) Q = e P ((2 : ℤ) • φ Q) := by
      rw [← neg_zsmul, hsmulL, hadj P Q, ← hsmulR]
      congr 1; simp only [neg_zsmul, zsmul_neg, neg_neg]
    rw [hneg, ← hsmulR, ← haddR]
  have htr : ∀ P : G, psi29 φ P + psi29d φ P = (10 : ℤ) • P := fun P => by
    unfold psi29 psi29d
    have h10 : (10 : ℤ) • P = (5 : ℤ) • P + (5 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h10]; abel
  have hnorm1 : ∀ P : G, psi29d φ (psi29 φ P) = (29 : ℤ) • P := fun P => by
    unfold psi29d psi29
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h29 : (29 : ℤ) • P = (25 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h29]; abel
  have hnorm2 : ∀ P : G, psi29 φ (psi29d φ P) = (29 : ℤ) • P := fun P => by
    unfold psi29 psi29d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h29 : (29 : ℤ) • P = (25 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h29]; abel
  have hdecomp : ∀ P : G, P = (3 : ℤ) • psi29d φ P + (3 : ℤ) • psi29 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (3 * 10 : ℤ) = 1 + 1 * 29 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h29G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi29 φ P = 0 → psi29 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h10P : (10 : ℤ) • P = psi29d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow10 : (e P Q) ^ (10 : ℤ) = 1 := by
      rw [← hsmulL 10 P Q, h10P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (10 * 3 - 29 * 1 : ℤ) := by norm_num
      _ = ((e P Q) ^ (10 : ℤ)) ^ (3 : ℤ) * (((e P Q) ^ (29 : ℤ)) ^ (1 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow10, h29e P Q]; simp
  have hiso2 : ∀ P Q : G, psi29d φ P = 0 → psi29d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h10P : (10 : ℤ) • P = psi29 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow10 : (e P Q) ^ (10 : ℤ) = 1 := by
      rw [← hsmulL 10 P Q, h10P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (10 * 3 - 29 * 1 : ℤ) := by norm_num
      _ = ((e P Q) ^ (10 : ℤ)) ^ (3 : ℤ) * (((e P Q) ^ (29 : ℤ)) ^ (1 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow10, h29e P Q]; simp
  have hker1 : ∀ P : G, psi29 φ ((3 : ℤ) • psi29d φ P) = 0 := fun P => by
    unfold psi29
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (5 : ℤ) 3, mul_comm (2 : ℤ) 3,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (5 : ℤ) • psi29d φ P + (2 : ℤ) • φ (psi29d φ P) = psi29 φ (psi29d φ P) := rfl
    rw [this, hnorm2 P, h29G P, zsmul_zero]
  have hker2 : ∀ P : G, psi29d φ ((3 : ℤ) • psi29 φ P) = 0 := fun P => by
    unfold psi29d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (5 : ℤ) 3, mul_comm (2 : ℤ) 3,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (5 : ℤ) • psi29 φ P - (2 : ℤ) • φ (psi29 φ P) = psi29d φ (psi29 φ P) := rfl
    rw [this, hnorm1 P, h29G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((3 : ℤ) • psi29d φ P) ((3 : ℤ) • psi29 φ Q) *
              e ((3 : ℤ) • psi29 φ P) ((3 : ℤ) • psi29d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      (e P (φ P)) ^ (2 : ℤ) = (e ((3 : ℤ) • psi29d φ P) ((3 : ℤ) • psi29 φ P)) ^ (10 : ℤ) := by
    intro P
    set P1 := (3 : ℤ) • psi29d φ P
    set P2 := (3 : ℤ) • psi29 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : (2 : ℤ) • φ P1 = (-5 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi29 at hk
      calc (2 : ℤ) • φ P1 = ((5 : ℤ) • P1 + (2 : ℤ) • φ P1) - (5 : ℤ) • P1 := by abel
        _ = 0 - (5 : ℤ) • P1 := by rw [hk]
        _ = (-5 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : (2 : ℤ) • φ P2 = (5 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi29d at hk
      calc (2 : ℤ) • φ P2 = (5 : ℤ) • P2 - ((5 : ℤ) • P2 - (2 : ℤ) • φ P2) := by abel
        _ = (5 : ℤ) • P2 - 0 := by rw [hk]
        _ = (5 : ℤ) • P2 := by abel
    have h2phiP : (2 : ℤ) • φ P = (-5 : ℤ) • P1 + (5 : ℤ) • P2 := by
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

end B59A_2
