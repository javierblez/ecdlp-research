import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B30H_2

def pi1 {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (Q : G) : G :=
  a • Q + b • φ Q

def pi2 {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (Q : G) : G :=
  (a - b) • Q - b • φ Q

/-- `j = 0` Split-Prime Torsion Eigenspace Decomposition `E[l] = ker(π_1) ⊕ ker(π_2)` Theorem
    over ANY `AddCommGroup G` (`l = a^2 - a*b + b^2`, `u*(2*a - b) + v*l = 1`). -/
theorem j0_split_prime_torsion_eigenspace_decomp {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcyc : ∀ Q : G, φ (φ Q) + φ Q + Q = 0)
    (a b u v : ℤ) (hcop : u * (2 * a - b) + v * (a ^ 2 - a * b + b ^ 2) = 1) :
    let l := a ^ 2 - a * b + b ^ 2
    (∀ P : G, l • P = 0 →
      let P1 := u • pi2 φ a b P
      let P2 := u • pi1 φ a b P
      P = P1 + P2 ∧ pi1 φ a b P1 = 0 ∧ pi2 φ a b P2 = 0) ∧
    (∀ Q : G, l • Q = 0 → pi1 φ a b Q = 0 → pi2 φ a b Q = 0 → Q = 0) := by
  dsimp only
  set l := a ^ 2 - a * b + b ^ 2
  have hφ2 : ∀ Q : G, φ (φ Q) = -φ Q - Q := fun Q => by
    have h := congrArg (fun x => x - φ Q - Q) (hcyc Q)
    calc φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := h
      _ = -φ Q - Q := by abel
  have hsum : ∀ Q : G, pi1 φ a b Q + pi2 φ a b Q = (2 * a - b) • Q := fun Q => by
    unfold pi1 pi2
    have h2 : (2 * a - b) • Q = a • Q + (a - b) • Q := by rw [← add_zsmul]; congr 1; ring
    rw [h2]; abel
  have hprod12 : ∀ Q : G, pi1 φ a b (pi2 φ a b Q) = l • Q := fun Q => by
    unfold pi1 pi2
    rw [zsmul_sub, map_sub, map_zsmul, map_zsmul, zsmul_sub, hφ2 Q,
        ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have c1 : a * (a - b) + b * b = l := by dsimp only [l]; ring
    have c2 : -(a * b) + (b * (a - b) + b * b) = 0 := by ring
    calc (a * (a - b)) • Q - (a * b) • φ Q + ((b * (a - b)) • φ Q - (b * b) • (-φ Q - Q))
        = ((a * (a - b)) • Q + (b * b) • Q) +
          ((-(a * b)) • φ Q + ((b * (a - b)) • φ Q + (b * b) • φ Q)) := by
            rw [zsmul_sub, zsmul_neg, neg_zsmul]; abel
      _ = (a * (a - b) + b * b) • Q + (-(a * b) + (b * (a - b) + b * b)) • φ Q := by
            rw [add_zsmul, add_zsmul, add_zsmul]
      _ = l • Q + (0 : ℤ) • φ Q := by rw [c1, c2]
      _ = l • Q := by simp
  have hprod21 : ∀ Q : G, pi2 φ a b (pi1 φ a b Q) = l • Q := fun Q => by
    unfold pi1 pi2
    rw [zsmul_add, map_add, map_zsmul, map_zsmul, zsmul_add, hφ2 Q,
        ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    have c1 : (a - b) * a + b * b = l := by dsimp only [l]; ring
    have c2 : (a - b) * b - b * a + b * b = 0 := by ring
    calc ((a - b) * a) • Q + ((a - b) * b) • φ Q - ((b * a) • φ Q + (b * b) • (-φ Q - Q))
        = (((a - b) * a) • Q + (b * b) • Q) +
          (((a - b) * b) • φ Q - (b * a) • φ Q + (b * b) • φ Q) := by
            rw [zsmul_sub, zsmul_neg]; abel
      _ = ((a - b) * a + b * b) • Q + ((a - b) * b - b * a + b * b) • φ Q := by
            rw [add_zsmul, add_zsmul, sub_zsmul]; abel
      _ = l • Q + (0 : ℤ) • φ Q := by rw [c1, c2]
      _ = l • Q := by simp
  have hlin1 : ∀ (k : ℤ) (Q : G), pi1 φ a b (k • Q) = k • pi1 φ a b Q := fun k Q => by
    unfold pi1; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                    mul_comm a k, mul_comm b k]
  have hlin2 : ∀ (k : ℤ) (Q : G), pi2 φ a b (k • Q) = k • pi2 φ a b Q := fun k Q => by
    unfold pi2; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                    mul_comm (a - b) k, mul_comm b k]
  refine ⟨?_, ?_⟩
  · intro P hP
    refine ⟨?_, ?_, ?_⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = (u * (2 * a - b) + v * l) • P := by rw [hcop]
        _ = u • ((2 * a - b) • P) + v • (l • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = u • (pi1 φ a b P + pi2 φ a b P) + v • 0 := by rw [← hsum P, hP]
        _ = u • pi2 φ a b P + u • pi1 φ a b P := by rw [zsmul_zero, add_zero, zsmul_add, add_comm]
    · rw [hlin1, hprod12, hP, zsmul_zero]
    · rw [hlin2, hprod21, hP, zsmul_zero]
  · intro Q hQ h1 h2
    have ht : (2 * a - b) • Q = 0 := by
      calc (2 * a - b) • Q = pi1 φ a b Q + pi2 φ a b Q := (hsum Q).symm
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = (u * (2 * a - b) + v * l) • Q := by rw [hcop]
      _ = u • ((2 * a - b) • Q) + v • (l • Q) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = u • 0 + v • 0 := by rw [ht, hQ]
      _ = 0 := by rw [zsmul_zero, zsmul_zero, add_zero]

end B30H_2
