import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B06F_1

theorem phi_walk_state {G : Type*} [AddCommGroup G] (phi : G →+ G)
    (P Q : G) (lam a b : ℤ)
    (hP : phi P = lam • P) (hQ : phi Q = lam • Q) :
    phi (a • P + b • Q) = (lam * a) • P + (lam * b) • Q := by
  rw [map_add, map_zsmul, map_zsmul, hP, hQ, ← mul_zsmul, ← mul_zsmul]
  have ha : a * lam = lam * a := by ring
  have hb : b * lam = lam * b := by ring
  rw [ha, hb]

theorem phi_sq_walk_state {G : Type*} [AddCommGroup G] (phi : G →+ G)
    (hphi : ∀ X, phi (phi X) + phi X + X = 0)
    (P Q : G) (lam a b : ℤ)
    (hP : phi P = lam • P) (hQ : phi Q = lam • Q) :
    phi (phi (a • P + b • Q)) = (-(lam + 1) * a) • P + (-(lam + 1) * b) • Q := by
  have hsq : phi (phi (a • P + b • Q)) = -phi (a • P + b • Q) - (a • P + b • Q) := by
    have h := hphi (a • P + b • Q)
    have hsub := congrArg (· - phi (a • P + b • Q) - (a • P + b • Q)) h
    have hl : phi (phi (a • P + b • Q)) + phi (a • P + b • Q) + (a • P + b • Q) -
        phi (a • P + b • Q) - (a • P + b • Q) = phi (phi (a • P + b • Q)) := by abel
    have hr : 0 - phi (a • P + b • Q) - (a • P + b • Q) =
        -phi (a • P + b • Q) - (a • P + b • Q) := by abel
    rw [hl, hr] at hsub
    exact hsub
  rw [hsq, phi_walk_state phi P Q lam a b hP hQ]
  have ha : (-(lam + 1) * a) • P = -((lam * a) • P) - a • P := by
    simp only [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]; congr 1; ring
  have hb : (-(lam + 1) * b) • Q = -((lam * b) • Q) - b • Q := by
    simp only [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]; congr 1; ring
  rw [ha, hb]
  abel

/-- `G_6` collision extraction for `X1 = φ(X2)` and `X1 = -φ(X2)`. -/
theorem g6_extract_phi_pm {G : Type*} [AddCommGroup G] (phi : G →+ G)
    (P Q : G) (lam a1 b1 a2 b2 : ℤ)
    (hP : phi P = lam • P) (hQ : phi Q = lam • Q) :
    (a1 • P + b1 • Q = phi (a2 • P + b2 • Q) → (b1 - lam * b2) • Q = (lam * a2 - a1) • P) ∧
    (a1 • P + b1 • Q = -phi (a2 • P + b2 • Q) → (b1 + lam * b2) • Q = (-(a1 + lam * a2)) • P) := by
  constructor
  · intro hcol
    rw [phi_walk_state phi P Q lam a2 b2 hP hQ] at hcol
    rw [sub_zsmul, sub_zsmul]
    have hsub := congrArg (· - a1 • P - (lam * b2) • Q) hcol
    have hl : a1 • P + b1 • Q - a1 • P - (lam * b2) • Q = b1 • Q + -((lam * b2) • Q) := by abel
    have hr : (lam * a2) • P + (lam * b2) • Q - a1 • P - (lam * b2) • Q = (lam * a2) • P + -(a1 • P) := by abel
    rw [hl, hr] at hsub
    exact hsub
  · intro hcol
    rw [phi_walk_state phi P Q lam a2 b2 hP hQ] at hcol
    rw [add_zsmul, neg_zsmul, add_zsmul]
    have hadd := congrArg (· + (lam * b2) • Q - a1 • P) hcol
    have hl : a1 • P + b1 • Q + (lam * b2) • Q - a1 • P = b1 • Q + (lam * b2) • Q := by abel
    have hr : -((lam * a2) • P + (lam * b2) • Q) + (lam * b2) • Q - a1 • P = -(a1 • P + (lam * a2) • P) := by abel
    rw [hl, hr] at hadd
    exact hadd

/-- `G_6` collision extraction for `X1 = φ^2(X2)` and `X1 = -φ^2(X2)`. -/
theorem g6_extract_phi_sq_pm {G : Type*} [AddCommGroup G] (phi : G →+ G)
    (hphi : ∀ X, phi (phi X) + phi X + X = 0)
    (P Q : G) (lam a1 b1 a2 b2 : ℤ)
    (hP : phi P = lam • P) (hQ : phi Q = lam • Q) :
    (a1 • P + b1 • Q = phi (phi (a2 • P + b2 • Q)) →
      (b1 + (lam + 1) * b2) • Q = (-((lam + 1) * a2) - a1) • P) ∧
    (a1 • P + b1 • Q = -phi (phi (a2 • P + b2 • Q)) →
      (b1 - (lam + 1) * b2) • Q = ((lam + 1) * a2 - a1) • P) := by
  constructor
  · intro hcol
    rw [phi_sq_walk_state phi hphi P Q lam a2 b2 hP hQ] at hcol
    have h1 : (-(lam + 1) * a2) • P = -(((lam + 1) * a2) • P) := by rw [← neg_zsmul]; congr 1; ring
    have h2 : (-(lam + 1) * b2) • Q = -(((lam + 1) * b2) • Q) := by rw [← neg_zsmul]; congr 1; ring
    rw [h1, h2] at hcol
    rw [add_zsmul, sub_zsmul, neg_zsmul]
    have hadd := congrArg (· + ((lam + 1) * b2) • Q - a1 • P) hcol
    have hl : a1 • P + b1 • Q + ((lam + 1) * b2) • Q - a1 • P = b1 • Q + ((lam + 1) * b2) • Q := by abel
    have hr : -(((lam + 1) * a2) • P) + -(((lam + 1) * b2) • Q) + ((lam + 1) * b2) • Q - a1 • P =
        -(((lam + 1) * a2) • P) + -(a1 • P) := by abel
    rw [hl, hr] at hadd
    exact hadd
  · intro hcol
    rw [phi_sq_walk_state phi hphi P Q lam a2 b2 hP hQ] at hcol
    have h1 : (-(lam + 1) * a2) • P = -(((lam + 1) * a2) • P) := by rw [← neg_zsmul]; congr 1; ring
    have h2 : (-(lam + 1) * b2) • Q = -(((lam + 1) * b2) • Q) := by rw [← neg_zsmul]; congr 1; ring
    rw [h1, h2] at hcol
    rw [sub_zsmul, sub_zsmul]
    have hsub := congrArg (· - a1 • P - ((lam + 1) * b2) • Q) hcol
    have hl : a1 • P + b1 • Q - a1 • P - ((lam + 1) * b2) • Q = b1 • Q + -(((lam + 1) * b2) • Q) := by abel
    have hr : -(-(((lam + 1) * a2) • P) + -(((lam + 1) * b2) • Q)) - a1 • P - ((lam + 1) * b2) • Q =
        ((lam + 1) * a2) • P + -(a1 • P) := by abel
    rw [hl, hr] at hsub
    exact hsub

end B06F_1
