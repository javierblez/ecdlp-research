import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B37G_2

def eHat {G GT : Type*} [AddCommGroup G] (e : G → G → GT) (φ : G →+ G) (A B : G) : GT :=
  e A (φ B)

/-- Verheul / Boneh-Franklin Distortion-Map Modified Type-1 Self-Pairing Bilinearity, Symmetry,
    Alternating Collapse Contrast & Exact Gap-DH DDH Decision Theorem. -/
theorem distortion_map_self_pairing_and_ddh_decision
    {G GT : Type*} [AddCommGroup G] [CommGroup GT]
    (e : G → G → GT) (φ : G →+ G)
    (he_add1 : ∀ A B C, e (A + B) C = e A C * e B C)
    (he_add2 : ∀ A B C, e A (B + C) = e A B * e A C)
    (he_z1 : ∀ (k : ℤ) A B, e (k • A) B = (e A B) ^ k)
    (he_z2 : ∀ (k : ℤ) A B, e A (k • B) = (e A B) ^ k)
    (he_alt : ∀ A, e A A = 1) (P : G) :
    (∀ A B C, eHat e φ (A + B) C = eHat e φ A C * eHat e φ B C ∧
      eHat e φ A (B + C) = eHat e φ A B * eHat e φ A C) ∧
    (∀ a b : ℤ, e (a • P) (b • P) = 1) ∧
    (∀ a b : ℤ, eHat e φ (a • P) (b • P) = (eHat e φ P P) ^ (a * b) ∧
      eHat e φ (a • P) (b • P) = eHat e φ (b • P) (a • P)) ∧
    (∀ (r : ℤ), (∀ k : ℤ, (eHat e φ P P) ^ k = 1 ↔ r ∣ k) →
      ∀ a b c : ℤ, eHat e φ (a • P) (b • P) = eHat e φ P (c • P) ↔ r ∣ (a * b - c)) := by
  have hpow : ∀ a b : ℤ, eHat e φ (a • P) (b • P) = (eHat e φ P P) ^ (a * b) := fun a b => by
    unfold eHat
    rw [map_zsmul, he_z1, he_z2, ← zpow_mul, mul_comm]
  refine ⟨fun A B C => ⟨he_add1 A B (φ C), by unfold eHat; rw [map_add, he_add2]⟩, ?_, ?_, ?_⟩
  · intro a b
    rw [he_z1, he_z2, he_alt, one_zpow, one_zpow]
  · intro a b
    refine ⟨hpow a b, ?_⟩
    rw [hpow a b, hpow b a, mul_comm]
  · intro r hord a b c
    have hR : eHat e φ P (c • P) = (eHat e φ P P) ^ c := by
      have h1 := hpow 1 c; rw [one_zsmul, one_mul] at h1; exact h1
    rw [hpow a b, hR]
    set g := eHat e φ P P
    constructor
    · intro heq
      apply (hord (a * b - c)).mp
      rw [zpow_sub, heq, mul_inv_cancel]
    · intro hdvd
      have hsub : g ^ (a * b - c) = 1 := (hord (a * b - c)).mpr hdvd
      calc g ^ (a * b) = g ^ (a * b - c + c) := by congr 1; ring
        _ = g ^ (a * b - c) * g ^ c := zpow_add g (a * b - c) c
        _ = 1 * g ^ c := by rw [hsub]
        _ = g ^ c := one_mul _

end B37G_2
