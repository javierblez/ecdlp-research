import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B54G_2

def gPsi {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (P : G) : G :=
  a • P + b • φ P

def gPsiBar {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (P : G) : G :=
  a • P - b • φ P

/-- Universal `j = 1728` (`φ^2 = -id`) Gaussian `ℤ[i]` Torsion Dichotomy over ANY `AddCommGroup G`:
    Universal Split-Prime `E[a^2 + b^2] = ker([a + bi]) ⊕ ker([a - bi])` & Universal Inert Free `G_4`-Orbits. -/
theorem universal_j1728_gaussian_torsion_splitting {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ (a b u v : ℤ), u * (2 * a) + v * (a ^ 2 + b ^ 2) = 1 →
      (∀ P : G, gPsiBar φ a b (gPsi φ a b P) = (a ^ 2 + b ^ 2) • P ∧
                gPsi φ a b (gPsiBar φ a b P) = (a ^ 2 + b ^ 2) • P ∧
                gPsi φ a b (gPsi φ a b P) - (2 * a) • gPsi φ a b P + (a ^ 2 + b ^ 2) • P = 0) ∧
      (∀ P : G, (a ^ 2 + b ^ 2) • P = 0 →
        let P1 := u • gPsiBar φ a b P
        let P2 := u • gPsi φ a b P
        P = P1 + P2 ∧ gPsi φ a b P1 = 0 ∧ gPsiBar φ a b P2 = 0 ∧
        (∀ Q1 Q2 : G, P = Q1 + Q2 → gPsi φ a b Q1 = 0 → gPsiBar φ a b Q2 = 0 → Q1 = P1 ∧ Q2 = P2))) ∧
    (∀ (l w1 w2 : ℤ), w1 * 2 + w2 * l = 1 →
      (∀ k : ℤ, ∃ s t : ℤ, s * (k ^ 2 + 1) + t * l = 1) →
      ∀ P : G, l • P = 0 → P ≠ 0 →
        (∀ k : ℤ, φ P ≠ k • P) ∧
        (P ≠ -P ∧ P ≠ φ P ∧ P ≠ -φ P ∧ φ P ≠ -φ P)) := by
  have hadd1 : ∀ a b P Q, gPsi φ a b (P + Q) = gPsi φ a b P + gPsi φ a b Q := fun a b P Q => by
    unfold gPsi; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ a b P Q, gPsiBar φ a b (P + Q) = gPsiBar φ a b P + gPsiBar φ a b Q := fun a b P Q => by
    unfold gPsiBar; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ a b k P, gPsi φ a b (k • P) = k • gPsi φ a b P := fun a b k P => by
    unfold gPsi; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm a k, mul_comm b k]
  have hsmul2 : ∀ a b k P, gPsiBar φ a b (k • P) = k • gPsiBar φ a b P := fun a b k P => by
    unfold gPsiBar; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm a k, mul_comm b k]
  have hnorm1 : ∀ a b P, gPsiBar φ a b (gPsi φ a b P) = (a ^ 2 + b ^ 2) • P := fun a b P => by
    unfold gPsiBar gPsi
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have ha : (a ^ 2 + b ^ 2) • P = (a * a) • P + (b * b) • P := by
      rw [← add_zsmul]; congr 1; ring
    have hab : (a * b) • φ P = (b * a) • φ P := by rw [mul_comm]
    rw [ha, hab]; abel
  have hnorm2 : ∀ a b P, gPsi φ a b (gPsiBar φ a b P) = (a ^ 2 + b ^ 2) • P := fun a b P => by
    unfold gPsi gPsiBar
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have ha : (a ^ 2 + b ^ 2) • P = (a * a) • P + (b * b) • P := by
      rw [← add_zsmul]; congr 1; ring
    have hab : (a * b) • φ P = (b * a) • φ P := by rw [mul_comm]
    rw [ha, hab]; abel
  have htr : ∀ a b P, gPsi φ a b P + gPsiBar φ a b P = (2 * a) • P := fun a b P => by
    unfold gPsi gPsiBar
    have h2a : (2 * a) • P = a • P + a • P := by rw [← add_zsmul]; congr 1; ring
    rw [h2a]; abel
  constructor
  · intro a b u v hbez
    constructor
    · intro P
      refine ⟨hnorm1 a b P, hnorm2 a b P, ?_⟩
      have h1 := htr a b (gPsi φ a b P)
      rw [hnorm1 a b P] at h1
      calc gPsi φ a b (gPsi φ a b P) - (2 * a) • gPsi φ a b P + (a ^ 2 + b ^ 2) • P
          = (gPsi φ a b (gPsi φ a b P) + (a ^ 2 + b ^ 2) • P) - (2 * a) • gPsi φ a b P := by abel
        _ = (2 * a) • gPsi φ a b P - (2 * a) • gPsi φ a b P := by rw [h1]
        _ = 0 := sub_self _
    · intro P hl
      dsimp only
      have hsum : u • gPsiBar φ a b P + u • gPsi φ a b P = P := by
        rw [← zsmul_add, add_comm, htr a b P, ← mul_zsmul]
        calc (u * (2 * a)) • P = (u * (2 * a)) • P + v • ((a ^ 2 + b ^ 2) • P) := by
              rw [hl, zsmul_zero, add_zero]
          _ = (u * (2 * a) + v * (a ^ 2 + b ^ 2)) • P := by rw [← mul_zsmul, ← add_zsmul]
          _ = P := by rw [hbez, one_zsmul]
      refine ⟨hsum.symm, by rw [hsmul1, hnorm2, hl, zsmul_zero], by rw [hsmul2, hnorm1, hl, zsmul_zero], ?_⟩
      intro Q1 Q2 hPQ hQ1 hQ2
      have hQ1_l : (a ^ 2 + b ^ 2) • Q1 = 0 := by rw [← hnorm1 a b Q1, hQ1]; unfold gPsiBar; simp [zsmul_zero]
      have hQ2_l : (a ^ 2 + b ^ 2) • Q2 = 0 := by rw [← hnorm2 a b Q2, hQ2]; unfold gPsi; simp [zsmul_zero]
      have hd1 : gPsiBar φ a b P = (2 * a) • Q1 := by
        rw [hPQ, hadd2, hQ2, add_zero]; have := htr a b Q1; rw [hQ1, zero_add] at this; exact this
      have hd2 : gPsi φ a b P = (2 * a) • Q2 := by
        rw [hPQ, hadd1, hQ1, zero_add]; have := htr a b Q2; rw [hQ2, add_zero] at this; exact this
      constructor
      · rw [hd1, ← mul_zsmul]
        calc Q1 = (u * (2 * a) + v * (a ^ 2 + b ^ 2)) • Q1 := by rw [hbez, one_zsmul]
          _ = (u * (2 * a)) • Q1 + v • ((a ^ 2 + b ^ 2) • Q1) := by rw [add_zsmul]; congr 1; rw [mul_zsmul]
          _ = (u * (2 * a)) • Q1 := by rw [hQ1_l, zsmul_zero, add_zero]
      · rw [hd2, ← mul_zsmul]
        calc Q2 = (u * (2 * a) + v * (a ^ 2 + b ^ 2)) • Q2 := by rw [hbez, one_zsmul]
          _ = (u * (2 * a)) • Q2 + v • ((a ^ 2 + b ^ 2) • Q2) := by rw [add_zsmul]; congr 1; rw [mul_zsmul]
          _ = (u * (2 * a)) • Q2 := by rw [hQ2_l, zsmul_zero, add_zero]
  · intro l w1 w2 h2bez hinert P hl hP
    have hno_eig : ∀ k : ℤ, φ P ≠ k • P := by
      intro k hk
      have h2 : φ (φ P) = (k ^ 2) • P := by
        rw [hk, map_zsmul, hk, ← mul_zsmul, ← sq]
      have h0 : (k ^ 2 + 1) • P = 0 := by
        calc (k ^ 2 + 1) • P = (k ^ 2) • P + P := by rw [add_zsmul, one_zsmul]
          _ = φ (φ P) + P := by rw [h2]
          _ = -P + P := by rw [hcm P]
          _ = 0 := neg_add_cancel P
      rcases hinert k with ⟨s, t, hst⟩
      apply hP
      calc P = (s * (k ^ 2 + 1) + t * l) • P := by rw [hst, one_zsmul]
        _ = s • ((k ^ 2 + 1) • P) + t • (l • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = 0 := by rw [h0, hl, zsmul_zero, zsmul_zero, add_zero]
    have h2ne : ∀ Q : G, l • Q = 0 → Q ≠ 0 → (2 : ℤ) • Q ≠ 0 := by
      intro Q hQl hQ0 h2Q
      apply hQ0
      calc Q = (w1 * 2 + w2 * l) • Q := by rw [h2bez, one_zsmul]
        _ = w1 • ((2 : ℤ) • Q) + w2 • (l • Q) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = 0 := by rw [h2Q, hQl, zsmul_zero, zsmul_zero, add_zero]
    have hφl : l • φ P = 0 := by rw [← map_zsmul, hl, map_zero]
    have hφne : φ P ≠ 0 := fun h0 => hno_eig 0 (by simpa using h0)
    refine ⟨hno_eig, ?_, ?_, ?_, ?_⟩
    · intro h; apply h2ne P hl hP; rw [two_zsmul]; calc P + P = P + (-P) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel P
    · exact fun h => hno_eig 1 (by simpa using h.symm)
    · intro h; apply hno_eig (-1); rw [neg_zsmul, one_zsmul]
      calc φ P = -(-φ P) := (neg_neg _).symm
        _ = -P := by rw [← h]
    · intro h; apply h2ne (φ P) hφl hφne; rw [two_zsmul]; calc φ P + φ P = φ P + (-φ P) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel _

end B54G_2
