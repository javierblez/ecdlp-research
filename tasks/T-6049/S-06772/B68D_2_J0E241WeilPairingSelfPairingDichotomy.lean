import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B68D_2

def psi241 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P + φ P

def psi241d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P - φ P

/-- `j = 0` Split-Prime `l = 241` (`[16 + ω]` / `[15 - ω]`, `70*31 - 9*241 = 1`)
    Symplectic Weil Pairing Theorem: Rosati Adjointness, Lagrangian Isotropy & Self-Pairing Dichotomy. -/
theorem j0_e241_weil_pairing_self_pairing_dichotomy
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0)
    (h241G : ∀ P : G, (241 : ℤ) • P = 0)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-Q - φ Q)) :
    (∀ P Q : G, e (psi241 φ P) Q = e P (psi241d φ Q) ∧ e (psi241d φ P) Q = e P (psi241 φ Q)) ∧
    (∀ P Q : G, psi241 φ P = 0 → psi241 φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, psi241d φ P = 0 → psi241d φ Q = 0 → e P Q = 1) ∧
    (∀ P Q : G, e P Q = e ((70 : ℤ) • psi241d φ P) ((70 : ℤ) • psi241 φ Q) *
                        e ((70 : ℤ) • psi241 φ P) ((70 : ℤ) • psi241d φ Q)) ∧
    (∀ P : G, e P (φ P) = (e ((70 : ℤ) • psi241d φ P) ((70 : ℤ) • psi241 φ P)) ^ (31 : ℤ)) ∧
    (∀ P : G, (psi241 φ P = 0 ∨ psi241d φ P = 0) → e P (φ P) = 1) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have he0L : ∀ Q : G, e 0 Q = 1 := fun Q => by
    have h := hsmulL 0 0 Q; simpa using h
  have he0R : ∀ P : G, e P 0 = 1 := fun P => by
    have h := hsmulR 0 P 0; simpa using h
  have h241e : ∀ P Q : G, (e P Q) ^ (241 : ℤ) = 1 := fun P Q => by
    rw [← hsmulL 241 P Q, h241G P, he0L Q]
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hadj1 : ∀ P Q : G, e (psi241 φ P) Q = e P (psi241d φ Q) := fun P Q => by
    unfold psi241 psi241d
    rw [haddL, hsmulL, hadj P Q, ← hsmulR, ← haddR]
    congr 1
    have h16 : (16 : ℤ) • Q = (15 : ℤ) • Q + Q := by
      calc (16 : ℤ) • Q = (15 + 1 : ℤ) • Q := by norm_num
        _ = (15 : ℤ) • Q + (1 : ℤ) • Q := add_zsmul Q 15 1
        _ = (15 : ℤ) • Q + Q := by rw [one_zsmul]
    rw [h16]; abel
  have hadj2 : ∀ P Q : G, e (psi241d φ P) Q = e P (psi241 φ Q) := fun P Q => by
    unfold psi241 psi241d
    rw [sub_eq_add_neg, haddL, hsmulL]
    have hneg : e (-φ P) Q = e P (Q + φ Q) := by
      rw [← neg_one_zsmul, hsmulL, hadj P Q, ← hsmulR, neg_one_zsmul]
      congr 1; abel
    rw [hneg, ← hsmulR, ← haddR]
    congr 1
    have h16 : (16 : ℤ) • Q = (15 : ℤ) • Q + Q := by
      calc (16 : ℤ) • Q = (15 + 1 : ℤ) • Q := by norm_num
        _ = (15 : ℤ) • Q + (1 : ℤ) • Q := add_zsmul Q 15 1
        _ = (15 : ℤ) • Q + Q := by rw [one_zsmul]
    rw [h16]; abel
  have htr : ∀ P : G, psi241 φ P + psi241d φ P = (31 : ℤ) • P := fun P => by
    unfold psi241 psi241d
    have h31 : (31 : ℤ) • P = (16 : ℤ) • P + (15 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h31]; abel
  have hnorm1 : ∀ P : G, psi241d φ (psi241 φ P) = (241 : ℤ) • P := fun P => by
    unfold psi241d psi241
    rw [map_add, map_zsmul, hφ2 P]
    simp only [zsmul_add, ← mul_zsmul]
    have h241 : (241 : ℤ) • P = (240 : ℤ) • P + P := by
      calc (241 : ℤ) • P = (240 + 1 : ℤ) • P := by norm_num
        _ = (240 : ℤ) • P + (1 : ℤ) • P := add_zsmul P 240 1
        _ = (240 : ℤ) • P + P := by rw [one_zsmul]
    have h16 : (16 : ℤ) • φ P = (15 : ℤ) • φ P + φ P := by
      calc (16 : ℤ) • φ P = (15 + 1 : ℤ) • φ P := by norm_num
        _ = (15 : ℤ) • φ P + (1 : ℤ) • φ P := add_zsmul (φ P) 15 1
        _ = (15 : ℤ) • φ P + φ P := by rw [one_zsmul]
    norm_num; rw [h241, h16]; abel
  have hnorm2 : ∀ P : G, psi241 φ (psi241d φ P) = (241 : ℤ) • P := fun P => by
    unfold psi241 psi241d
    rw [map_sub, map_zsmul, hφ2 P]
    simp only [zsmul_sub, ← mul_zsmul]
    have h241 : (241 : ℤ) • P = (240 : ℤ) • P + P := by
      calc (241 : ℤ) • P = (240 + 1 : ℤ) • P := by norm_num
        _ = (240 : ℤ) • P + (1 : ℤ) • P := add_zsmul P 240 1
        _ = (240 : ℤ) • P + P := by rw [one_zsmul]
    have h16 : (16 : ℤ) • φ P = (15 : ℤ) • φ P + φ P := by
      calc (16 : ℤ) • φ P = (15 + 1 : ℤ) • φ P := by norm_num
        _ = (15 : ℤ) • φ P + (1 : ℤ) • φ P := add_zsmul (φ P) 15 1
        _ = (15 : ℤ) • φ P + φ P := by rw [one_zsmul]
    norm_num; rw [h241, h16]; abel
  have hdecomp : ∀ P : G, P = (70 : ℤ) • psi241d φ P + (70 : ℤ) • psi241 φ P := fun P => by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (70 * 31 : ℤ) = 1 + 9 * 241 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h241G P, zsmul_zero, add_zero]
  have hiso1 : ∀ P Q : G, psi241 φ P = 0 → psi241 φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h31P : (31 : ℤ) • P = psi241d φ P := by
      have := htr P; rw [hP, zero_add] at this; exact this.symm
    have hpow31 : (e P Q) ^ (31 : ℤ) = 1 := by
      rw [← hsmulL 31 P Q, h31P, hadj2 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (31 * 70 - 241 * 9 : ℤ) := by norm_num
      _ = ((e P Q) ^ (31 : ℤ)) ^ (70 : ℤ) * (((e P Q) ^ (241 : ℤ)) ^ (9 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow31, h241e P Q]; simp
  have hiso2 : ∀ P Q : G, psi241d φ P = 0 → psi241d φ Q = 0 → e P Q = 1 := by
    intro P Q hP hQ
    have h31P : (31 : ℤ) • P = psi241 φ P := by
      have := htr P; rw [hP, add_zero] at this; exact this.symm
    have hpow31 : (e P Q) ^ (31 : ℤ) = 1 := by
      rw [← hsmulL 31 P Q, h31P, hadj1 P Q, hQ, he0R P]
    calc e P Q = (e P Q) ^ (1 : ℤ) := by simp
      _ = (e P Q) ^ (31 * 70 - 241 * 9 : ℤ) := by norm_num
      _ = ((e P Q) ^ (31 : ℤ)) ^ (70 : ℤ) * (((e P Q) ^ (241 : ℤ)) ^ (9 : ℤ))⁻¹ := by
            rw [zpow_sub, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpow31, h241e P Q]; simp
  have hker1 : ∀ P : G, psi241 φ ((70 : ℤ) • psi241d φ P) = 0 := fun P => by
    unfold psi241
    rw [map_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 70, mul_zsmul, ← zsmul_add]
    have : (16 : ℤ) • psi241d φ P + φ (psi241d φ P) = psi241 φ (psi241d φ P) := rfl
    rw [this, hnorm2 P, h241G P, zsmul_zero]
  have hker2 : ∀ P : G, psi241d φ ((70 : ℤ) • psi241 φ P) = 0 := fun P => by
    unfold psi241d
    rw [map_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 70, mul_zsmul, ← zsmul_sub]
    have : (15 : ℤ) • psi241 φ P - φ (psi241 φ P) = psi241d φ (psi241 φ P) := rfl
    rw [this, hnorm1 P, h241G P, zsmul_zero]
  have hsplit : ∀ P Q : G,
      e P Q = e ((70 : ℤ) • psi241d φ P) ((70 : ℤ) • psi241 φ Q) *
              e ((70 : ℤ) • psi241 φ P) ((70 : ℤ) • psi241d φ Q) := by
    intro P Q
    conv_lhs => rw [hdecomp P, hdecomp Q]
    rw [haddL, haddR, haddR]
    rw [hiso1 _ _ (hker1 P) (hker1 Q), hiso2 _ _ (hker2 P) (hker2 Q), one_mul, mul_one]
  have hself : ∀ P : G,
      e P (φ P) = (e ((70 : ℤ) • psi241d φ P) ((70 : ℤ) • psi241 φ P)) ^ (31 : ℤ) := by
    intro P
    set P1 := (70 : ℤ) • psi241d φ P
    set P2 := (70 : ℤ) • psi241 φ P
    have hP_eq : P = P1 + P2 := hdecomp P
    have hP1 : φ P1 = (-16 : ℤ) • P1 := by
      have hk := hker1 P; unfold psi241 at hk
      calc φ P1 = ((16 : ℤ) • P1 + φ P1) - (16 : ℤ) • P1 := by abel
        _ = 0 - (16 : ℤ) • P1 := by rw [hk]
        _ = (-16 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
    have hP2 : φ P2 = (15 : ℤ) • P2 := by
      have hk := hker2 P; unfold psi241d at hk
      calc φ P2 = (15 : ℤ) • P2 - ((15 : ℤ) • P2 - φ P2) := by abel
        _ = (15 : ℤ) • P2 - 0 := by rw [hk]
        _ = (15 : ℤ) • P2 := by abel
    have hphiP : φ P = (-16 : ℤ) • P1 + (15 : ℤ) • P2 := by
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

end B68D_2
