import Mathlib.Tactic.Ring

namespace B24E_1

def fp6Add {R : Type*} [CommRing R] (a b : R × R × R) : R × R × R :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  (a.1 * b.1 + xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + xi * a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

def fp6Norm {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R :=
  a.1 ^ 3 + xi * a.2.1 ^ 3 + xi ^ 2 * a.2.2 ^ 3 - 3 * xi * a.1 * a.2.1 * a.2.2

/-- `F_{p^6}/F_{p^2}` `p^2`-Frobenius automorphism `π_2(a0, a1, a2) = (a0, γ*a1, γ^2*a2)` (`γ^3 = 1`). -/
def frob6 {R : Type*} [CommRing R] (γ : R) (a : R × R × R) : R × R × R :=
  (a.1, γ * a.2.1, γ ^ 2 * a.2.2)

/-- `F_{p^6}` `p^2`-Frobenius Order-3 Ring Automorphism & Norm-Invariance Theorem over ANY `CommRing R`. -/
theorem fp6_p2_frobenius_automorphism_laws {R : Type*} [CommRing R]
    (xi γ c : R) (a b : R × R × R) (hγ : γ ^ 3 = 1) :
    (frob6 γ (1, 0, 0) = (1, 0, 0)) ∧
    (frob6 γ (fp6Add a b) = fp6Add (frob6 γ a) (frob6 γ b)) ∧
    (frob6 γ (fp6Mul xi a b) = fp6Mul xi (frob6 γ a) (frob6 γ b)) ∧
    (frob6 γ (frob6 γ (frob6 γ a)) = a) ∧
    (fp6Norm xi (frob6 γ a) = fp6Norm xi a) ∧
    (frob6 γ (c, 0, 0) = (c, 0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold frob6; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold frob6 fp6Add; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold frob6 fp6Mul; dsimp only
    apply Prod.ext
    · calc a.1 * b.1 + xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1)
          = a.1 * b.1 + 1 * (xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1)) := by ring
        _ = a.1 * b.1 + γ ^ 3 * (xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1)) := by rw [hγ]
        _ = a.1 * b.1 + xi * (γ * a.2.1 * (γ ^ 2 * b.2.2) + γ ^ 2 * a.2.2 * (γ * b.2.1)) := by ring
    apply Prod.ext
    · calc γ * (a.1 * b.2.1 + a.2.1 * b.1 + xi * a.2.2 * b.2.2)
          = γ * (a.1 * b.2.1 + a.2.1 * b.1) + 1 * (γ * xi * a.2.2 * b.2.2) := by ring
        _ = γ * (a.1 * b.2.1 + a.2.1 * b.1) + γ ^ 3 * (γ * xi * a.2.2 * b.2.2) := by rw [hγ]
        _ = a.1 * (γ * b.2.1) + γ * a.2.1 * b.1 + xi * (γ ^ 2 * a.2.2) * (γ ^ 2 * b.2.2) := by ring
    · ring
  · unfold frob6; dsimp only
    apply Prod.ext; · rfl
    apply Prod.ext
    · calc γ * (γ * (γ * a.2.1)) = γ ^ 3 * a.2.1 := by ring
        _ = 1 * a.2.1 := by rw [hγ]
        _ = a.2.1 := one_mul _
    · calc γ ^ 2 * (γ ^ 2 * (γ ^ 2 * a.2.2)) = (γ ^ 3) ^ 2 * a.2.2 := by ring
        _ = 1 ^ 2 * a.2.2 := by rw [hγ]
        _ = a.2.2 := by ring
  · unfold fp6Norm frob6; dsimp only
    calc a.1 ^ 3 + xi * (γ * a.2.1) ^ 3 + xi ^ 2 * (γ ^ 2 * a.2.2) ^ 3 -
          3 * xi * a.1 * (γ * a.2.1) * (γ ^ 2 * a.2.2)
        = a.1 ^ 3 + γ ^ 3 * (xi * a.2.1 ^ 3) + (γ ^ 3) ^ 2 * (xi ^ 2 * a.2.2 ^ 3) -
          γ ^ 3 * (3 * xi * a.1 * a.2.1 * a.2.2) := by ring
      _ = a.1 ^ 3 + 1 * (xi * a.2.1 ^ 3) + 1 ^ 2 * (xi ^ 2 * a.2.2 ^ 3) -
          1 * (3 * xi * a.1 * a.2.1 * a.2.2) := by rw [hγ]
      _ = a.1 ^ 3 + xi * a.2.1 ^ 3 + xi ^ 2 * a.2.2 ^ 3 - 3 * xi * a.1 * a.2.1 * a.2.2 := by ring
  · unfold frob6; apply Prod.ext; · rfl
    apply Prod.ext <;> ring

end B24E_1
