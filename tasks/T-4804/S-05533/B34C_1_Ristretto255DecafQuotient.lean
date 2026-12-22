import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B34C_1

def eqH {G : Type*} [AddCommGroup G] (h : ℤ) (P Q : G) : Prop :=
  h • (P - Q) = 0

/-- Ristretto255 / Decaf (Hamburg 2015 / RFC 9496) Cofactor-`h` Prime-Order Quotient Group
    Congruence & Canonical Prime-Order Projection Theorem over ANY `AddCommGroup G`. -/
theorem ristretto255_decaf_quotient_group {G : Type*} [AddCommGroup G]
    (h l u v : ℤ) (hord : ∀ P : G, (h * l) • P = 0) (hcop : u * h + v * l = 1) :
    let proj : G → G := fun P => (u * h) • P
    (∀ P : G, eqH h P P) ∧
    (∀ P Q : G, eqH h P Q ↔ h • P = h • Q) ∧
    (∀ P1 Q1 P2 Q2 : G, eqH h P1 Q1 → eqH h P2 Q2 → eqH h (P1 + P2) (Q1 + Q2)) ∧
    (∀ (k : ℤ) (P Q : G), eqH h P Q → eqH h (k • P) (k • Q)) ∧
    (∀ P : G, eqH h (l • P) 0) ∧
    (∀ P : G, eqH h (proj P) P ∧ l • proj P = 0 ∧ proj (proj P) = proj P) ∧
    (∀ P Q : G, eqH h P Q ↔ proj P = proj Q) := by
  dsimp only
  have hiff : ∀ P Q : G, eqH h P Q ↔ h • P = h • Q := fun P Q => by
    unfold eqH; rw [zsmul_sub, sub_eq_zero]
  have hproj_ord : ∀ P : G, l • ((u * h) • P) = 0 := fun P => by
    calc l • ((u * h) • P) = (u * (h * l)) • P := by rw [← mul_zsmul]; congr 1; ring
      _ = u • ((h * l) • P) := mul_zsmul P u (h * l)
      _ = u • 0 := by rw [hord P]
      _ = 0 := zsmul_zero u
  have hproj_eq : ∀ P : G, eqH h ((u * h) • P) P := fun P => by
    rw [hiff]
    calc h • ((u * h) • P) = (u * h) • (h • P) := by rw [← mul_zsmul, ← mul_zsmul, mul_comm]
      _ = (u * h) • (h • P) + v • ((h * l) • P) := by rw [hord P, zsmul_zero, add_zero]
      _ = (u * h + v * l) • (h • P) := by
            rw [add_zsmul, ← mul_zsmul, ← mul_zsmul]; congr 1; rw [← mul_zsmul]; congr 1; ring
      _ = (1 : ℤ) • (h • P) := by rw [hcop]
      _ = h • P := one_zsmul _
  refine ⟨fun P => by unfold eqH; rw [sub_self, zsmul_zero], hiff, ?_, ?_, ?_, ?_, ?_⟩
  · intro P1 Q1 P2 Q2 h1 h2
    rw [hiff] at h1 h2 ⊢
    rw [zsmul_add, zsmul_add, h1, h2]
  · intro k P Q h1
    rw [hiff] at h1 ⊢
    calc h • (k • P) = k • (h • P) := by rw [← mul_zsmul, ← mul_zsmul, mul_comm]
      _ = k • (h • Q) := by rw [h1]
      _ = h • (k • Q) := by rw [← mul_zsmul, ← mul_zsmul, mul_comm]
  · intro P
    rw [hiff, zsmul_zero, ← mul_zsmul, hord P]
  · intro P
    refine ⟨hproj_eq P, hproj_ord P, ?_⟩
    have h1 := (hiff _ _).mp (hproj_eq P)
    calc (u * h) • ((u * h) • P) = u • (h • ((u * h) • P)) := mul_zsmul _ u h
      _ = u • (h • P) := by rw [h1]
      _ = (u * h) • P := (mul_zsmul P u h).symm
  · intro P Q
    constructor
    · intro h1
      have h2 := (hiff P Q).mp h1
      calc (u * h) • P = u • (h • P) := mul_zsmul P u h
        _ = u • (h • Q) := by rw [h2]
        _ = (u * h) • Q := (mul_zsmul Q u h).symm
    · intro hp
      rw [hiff]
      calc h • P = h • ((u * h) • P) := ((hiff _ _).mp (hproj_eq P)).symm
        _ = h • ((u * h) • Q) := by rw [hp]
        _ = h • Q := (hiff _ _).mp (hproj_eq Q)

end B34C_1
