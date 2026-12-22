import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B51H_1

abbrev F9 (R : Type*) := R × R × R
abbrev F18 (R : Type*) := F9 R × F9 R

def zero9 {R : Type*} [CommRing R] : F9 R := (0, 0, 0)
def one9 {R : Type*} [CommRing R] : F9 R := (1, 0, 0)
def add9 {R : Type*} [CommRing R] (x y : F9 R) : F9 R := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def sub9 {R : Type*} [CommRing R] (x y : F9 R) : F9 R := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)
def neg9 {R : Type*} [CommRing R] (x : F9 R) : F9 R := (-x.1, -x.2.1, -x.2.2)
def mulW {R : Type*} [CommRing R] (ξ : R) (x : F9 R) : F9 R := (ξ * x.2.2, x.1, x.2.1)

def mul9 {R : Type*} [CommRing R] (ξ : R) (x y : F9 R) : F9 R :=
  (x.1 * y.1 + ξ * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + ξ * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

def norm9 {R : Type*} [CommRing R] (ξ : R) (x : F9 R) : R :=
  x.1 ^ 3 + ξ * x.2.1 ^ 3 + ξ ^ 2 * x.2.2 ^ 3 - 3 * ξ * x.1 * x.2.1 * x.2.2

def conj18 {R : Type*} [CommRing R] (u : F18 R) : F18 R := (u.1, neg9 u.2)

def mul18 {R : Type*} [CommRing R] (ξ : R) (u v : F18 R) : F18 R :=
  (add9 (mul9 ξ u.1 v.1) (mulW ξ (mul9 ξ u.2 v.2)),
   add9 (mul9 ξ u.1 v.2) (mul9 ξ u.2 v.1))

def norm18_9 {R : Type*} [CommRing R] (ξ : R) (u : F18 R) : F9 R :=
  sub9 (mul9 ξ u.1 u.1) (mulW ξ (mul9 ξ u.2 u.2))

/-- `KSS18` (`k = 18, j = 0`) Sextic-over-Cubic Target-Group Tower `F_{p^18} = F_{p^9}[z]/(z^2 - w)`:
    Cubic & Relative Norm Multiplicativity, `G_{Φ_18}` Unitary Inversion & Fast Unitary Squaring. -/
theorem kss18_fp18_tower_unitary_inversion_and_squaring {R : Type*} [CommRing R] (ξ : R) :
    (∀ x y : F9 R, norm9 ξ (mul9 ξ x y) = norm9 ξ x * norm9 ξ y) ∧
    (∀ u v : F18 R,
      conj18 (mul18 ξ u v) = mul18 ξ (conj18 u) (conj18 v) ∧
      mul18 ξ u (conj18 u) = (norm18_9 ξ u, zero9) ∧
      norm18_9 ξ (mul18 ξ u v) = mul9 ξ (norm18_9 ξ u) (norm18_9 ξ v)) ∧
    (∀ u : F18 R, norm18_9 ξ u = one9 →
      mul18 ξ u (conj18 u) = (one9, zero9) ∧
      mul18 ξ u u = (sub9 (add9 (mul9 ξ u.1 u.1) (mul9 ξ u.1 u.1)) one9,
                     add9 (mul9 ξ u.1 u.2) (mul9 ξ u.1 u.2))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
    unfold norm9 mul9; dsimp only; ring
  · rintro ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ ⟨⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold conj18 mul18 add9 neg9 mulW mul9; dsimp only
      apply Prod.ext
      · apply Prod.ext; · ring
        apply Prod.ext <;> ring
      · apply Prod.ext; · ring
        apply Prod.ext <;> ring
    · unfold conj18 mul18 norm18_9 add9 sub9 neg9 mulW mul9 zero9; dsimp only
      apply Prod.ext
      · apply Prod.ext; · ring
        apply Prod.ext <;> ring
      · apply Prod.ext; · ring
        apply Prod.ext <;> ring
    · unfold norm18_9 mul18 add9 sub9 mulW mul9; dsimp only
      apply Prod.ext; · ring
      apply Prod.ext <;> ring
  · rintro ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ hunit
    have hu1 : mul18 ξ ((a0, a1, a2), (b0, b1, b2)) (conj18 ((a0, a1, a2), (b0, b1, b2))) = (one9, zero9) := by
      have h : mul18 ξ ((a0, a1, a2), (b0, b1, b2)) (conj18 ((a0, a1, a2), (b0, b1, b2))) =
          (norm18_9 ξ ((a0, a1, a2), (b0, b1, b2)), zero9) := by
        unfold conj18 mul18 norm18_9 add9 sub9 neg9 mulW mul9 zero9; dsimp only
        apply Prod.ext
        · apply Prod.ext; · ring
          apply Prod.ext <;> ring
        · apply Prod.ext; · ring
          apply Prod.ext <;> ring
      rw [h, hunit]
    refine ⟨hu1, ?_⟩
    unfold norm18_9 sub9 mulW mul9 one9 at hunit; dsimp only at hunit
    rcases Prod.mk.inj hunit with ⟨hu_1, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hu_2, hu_3⟩
    unfold mul18 add9 sub9 mulW mul9 one9; dsimp only
    apply Prod.ext
    · apply Prod.ext
      · calc (a0 * a0 + ξ * (a1 * a2 + a2 * a1)) + ξ * (b0 * b2 + b1 * b1 + b2 * b0)
            = (a0 * a0 + ξ * (a1 * a2 + a2 * a1)) + (a0 * a0 + ξ * (a1 * a2 + a2 * a1)) -
              ((a0 * a0 + ξ * (a1 * a2 + a2 * a1)) - ξ * (b0 * b2 + b1 * b1 + b2 * b0)) := by ring
          _ = (a0 * a0 + ξ * (a1 * a2 + a2 * a1)) + (a0 * a0 + ξ * (a1 * a2 + a2 * a1)) - 1 := by rw [hu_1]
      · apply Prod.ext
        · calc (a0 * a1 + a1 * a0 + ξ * a2 * a2) + (b0 * b0 + ξ * (b1 * b2 + b2 * b1))
              = (a0 * a1 + a1 * a0 + ξ * a2 * a2) + (a0 * a1 + a1 * a0 + ξ * a2 * a2) -
                ((a0 * a1 + a1 * a0 + ξ * a2 * a2) - (b0 * b0 + ξ * (b1 * b2 + b2 * b1))) := by ring
            _ = (a0 * a1 + a1 * a0 + ξ * a2 * a2) + (a0 * a1 + a1 * a0 + ξ * a2 * a2) - 0 := by rw [hu_2]
        · calc (a0 * a2 + a1 * a1 + a2 * a0) + (b0 * b1 + b1 * b0 + ξ * b2 * b2)
              = (a0 * a2 + a1 * a1 + a2 * a0) + (a0 * a2 + a1 * a1 + a2 * a0) -
                ((a0 * a2 + a1 * a1 + a2 * a0) - (b0 * b1 + b1 * b0 + ξ * b2 * b2)) := by ring
            _ = (a0 * a2 + a1 * a1 + a2 * a0) + (a0 * a2 + a1 * a1 + a2 * a0) - 0 := by rw [hu_3]
    · apply Prod.ext; · ring
      apply Prod.ext <;> ring

end B51H_1
