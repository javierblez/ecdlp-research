import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B60A_2

def psi37 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (6 : ℤ) • P + φ P

def psi37d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (6 : ℤ) • P - φ P

/-- `j = 1728` Split-Prime `l = 37` (`[6 + i]` / `[6 - i]`, `34*12 - 11*37 = 1`) Symplectic Weil Pairing Theorem:
    Rosati Adjointness, Lagrangian Isotropy, Cross-Pairing Splitting & Self-Pairing Dichotomy. -/
theorem j1728_e37_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P)
    (h37G : ∀ P : G, (37 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-φ Q)) :
    (∀ P Q : G, e (psi37 φ P) Q = e P (psi37d φ Q) ∧ e (psi37d φ P) Q = e P (psi37 φ Q)) ∧
    (∀ P Q : G, psi37 φ P = 0 → psi37 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi37d φ P = 0 → psi37d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((34 : ℤ) • psi37d φ P) ((34 : ℤ) • psi37 φ Q) *
                        e ((34 : ℤ) • psi37 φ P) ((34 : ℤ) • psi37d φ Q)) ∧
    (∀ P : G, e P (φ P) = (e ((34 : ℤ) • psi37d φ P) ((34 : ℤ) • psi37 φ P)) ^ (12 : ℤ)) ∧
    (∀ P : G, (psi37 φ P = 0 ∨ psi37d φ P = 0) → e P (φ P) = 1) := by
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h37e : ∀ P Q : G, (e P Q) ^ (37 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 37 P Q, h37G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi37 φ P) Q = e P (psi37d φ Q) := fun P Q => by
    unfold psi37 psi37d
    rw [haddL, sub_eq_add_neg, haddR, hsmulL, hsmulR, hadj P Q]
  have hadj2 : ∀ P Q : G, e (psi37d φ P) Q = e P (psi37 φ Q) := fun P Q => by
    unfold psi37 psi37d
    rw [sub_eq_add_neg, haddL, haddR, hsmulL, hsmulR]
    have hneg : e (-φ P) Q = e P (φ Q) := by
      have h1 : -φ P = (-1 : ℤ) • φ P := by simp
      rw [h1, hsmulL, hadj P Q]
      have h2 : -φ Q = (-1 : ℤ) • φ Q := by simp
      rw [h2, hsmulR, ← zpow_mul]; norm_num
    rw [hneg]
  have htr : ∀ P : G, psi37 φ P + psi37d φ P = (12 : ℤ) • P := fun P => by
    unfold psi37 psi37d
    have h12 : (12 : ℤ) • P = (6 : ℤ) • P + (6 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h12]; abel
  have hnorm1 : ∀ P : G, psi37d φ (psi37 φ P) = (37 : ℤ) • P := fun P => by
    unfold psi37d psi37
    rw [map_add, map_zsmul, hcm P]
    simp only [zsmul_add, ← mul_zsmul]
    have h37 : (37 : ℤ) • P = (36 : ℤ) • P + P := by
      calc (37 : ℤ) • P = (36 + 1 : ℤ) • P := by norm_num
        _ = (36 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h37]; abel
  have hnorm2 : ∀ P : G, psi37 φ (psi37d φ P) = (37 : ℤ) • P := fun P => by
    unfold psi37 psi37d
    rw [map_sub, map_zsmul, hcm P]
    simp only [zsmul_sub, ← mul_zsmul]
    have h37 : (37 : ℤ) • P = (36 : ℤ) • P + P := by
      calc (37 : ℤ) • P = (36 + 1 : ℤ) • P := by norm_num
        _ = (36 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h37]; abel
  have hdecomp : ∀ P : G, P = (34 : ℤ) • psi37d φ P + (34 : ℤ) • psi37 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (34 * 12 : ℤ) = 1 + 11 * 37 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h37G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi37 φ P = 0 → psi37 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h12P : (12 : ℤ) • P = psi37d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow12 : (e P Q) ^ (12 : ℤ) = 1 := by
      rw [← hsmulL 12 P Q, h12P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (12 * 34 - 37 * 11 : ℤ) := by norm_num
      _ = ((e P Q) ^ (12 : ℤ)) ^ (34 : ℤ) * (((e P Q) ^ (37 : ℤ)) ^ (11 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow12, h37e P Q]; simp
  have hiso2 : ∀ P Q : G, psi37d φ P = 0 → psi37d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h12P : (12 : ℤ) • P = psi37 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow12 : (e P Q) ^ (12 : ℤ) = 1 := by
      rw [← hsmulL 12 P Q, h12P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (12 * 34 - 37 * 11 : ℤ) := by norm_num
      _ = ((e P Q) ^ (12 : ℤ)) ^ (34 : ℤ) * (((e P Q) ^ (37 : ℤ)) ^ (11 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow12, h37e P Q]; simp
  have hker1 : ∀ P : G, psi37 φ ((34 : ℤ) • psi37d φ P) = 0 := fun P => by
    unfold psi37
    rw [map_zsmul, ← mul_zsmul, mul_comm (6 : ℤ) 34, mul_zsmul, ← zsmul_add]
    have : (6 : ℤ) • psi37d φ P + φ (psi37d φ P) = psi37 φ (psi37d φ P) := rfl
    rw [this, hnorm2 P, h37G P, zsmul_zero]
  have hker2 : ∀ P : G, psi37d φ ((34 : ℤ) • psi37 φ P) = 0 := fun P => by
    unfold psi37d
    rw [map_zsmul, ← mul_zsmul, mul_comm (6 : ℤ) 34, mul_zsmul, ← zsmul_sub]
    have : (6 : ℤ) • psi37 φ P - φ (psi37 φ P) = psi37d φ (psi37 φ P) := rfl
    rw [this, hnorm1 P, h37G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((34 : ℤ) • psi37d φ P) ((34 : ℤ) • psi37 φ Q) *
              e ((34 : ℤ) • psi37 φ P) ((34 : ℤ) • psi37d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      e P (φ P) = (e ((34 : ℤ) • psi37d φ P) ((34 : ℤ) • psi37 φ P)) ^ (12 : ℤ) := by
    intro P
    set P1 := (34 : ℤ) • psi37d φ P
    set P2 := (34 : ℤ) • psi37 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : φ P1 = (-6 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi37 at hk
      calc φ P1 = ((6 : ℤ) • P1 + φ P1) - (6 : ℤ) • P1 := by abel
        _ = 0 - (6 : ℤ) • P1 := by rw [hk]
        _ = (-6 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : φ P2 = (6 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi37d at hk
      calc φ P2 = (6 : ℤ) • P2 - ((6 : ℤ) • P2 - φ P2) := by abel
        _ = (6 : ℤ) • P2 - 0 := by rw [hk]
        _ = (6 : ℤ) • P2 := by abel
    have hphiP : φ P = (-6 : ℤ) • P1 + (6 : ℤ) • P2 := by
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

end B60A_2
