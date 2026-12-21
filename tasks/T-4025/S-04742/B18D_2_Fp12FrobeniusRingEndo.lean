import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B18D_2

abbrev Tower6 (R : Type*) := R × R × R × R × R × R

def t6Add {R : Type*} [CommRing R] (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5)

def t6Mul {R : Type*} [CommRing R] (xi : R) (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 * b0 + xi * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + xi * (a3 * b5 + a4 * b4 + a5 * b3),
   a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + xi * (a4 * b5 + a5 * b4),
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + xi * (a5 * b5),
   a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0)

/-- Fast precomputed `F_{p^{12}}` Frobenius map `frob12(∑ a_k w^k) = ∑ (g^k * σ(a_k)) w^k`. -/
def frob12 {R : Type*} [CommRing R] (σ : R →+* R) (g : R) (a : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  (σ a0, g * σ a1, g ^ 2 * σ a2, g ^ 3 * σ a3, g ^ 4 * σ a4, g ^ 5 * σ a5)

/-- Exact Ring-Endomorphism Theorem for the `F_{p^{12}}` Frobenius map over ANY `CommRing R` and
    base Frobenius hom `σ : R →+* R`: whenever `σ(xi) = xi * g^6` (i.e. `g = xi^((p-1)/6)` in `F_{p^2}`),
    `frob12` preserves `1`, `+`, and full sextic-tower multiplication `t6Mul xi` identically! -/
theorem fp12_frob_is_ring_endo {R : Type*} [CommRing R] (σ : R →+* R) (xi g : R)
    (hg : σ xi = xi * g ^ 6) (A B : Tower6 R) :
    (frob12 σ g (1, 0, 0, 0, 0, 0) = (1, 0, 0, 0, 0, 0)) ∧
    (frob12 σ g (t6Add A B) = t6Add (frob12 σ g A) (frob12 σ g B)) ∧
    (frob12 σ g (t6Mul xi A B) = t6Mul xi (frob12 σ g A) (frob12 σ g B)) := by
  rcases A with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases B with ⟨b0, b1, b2, b3, b4, b5⟩
  unfold frob12 t6Add t6Mul
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_one, map_zero, mul_zero]
  · simp only [map_add]
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · simp only [map_add, map_mul, hg]
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B18D_2
