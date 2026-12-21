import Mathlib.Tactic.Ring

namespace B21F_2

def rKSS18 {R : Type*} [CommRing R] (w : R) : R := 343 * w ^ 6 + 37 * w ^ 3 + 1
def lamKSS18 {R : Type*} [CommRing R] (w : R) : R := 343 * w ^ 3 + 18
def eNorm {R : Type*} [CommRing R] (a b : R) : R := a ^ 2 - a * b + b ^ 2

/-- Universal `KSS18` (`k = 18, j = 0, u = 7*w`) Closed-Form GLV Eigenvalue & Optimal Hexagonal
    Short Lattice Basis Theorem over ANY `CommRing R`:
    1. `λ_KSS18(w) = 343*w^3 + 18` satisfies `λ^2 + λ + 1 = 343 * r_KSS18(w)` identically!
    2. Short basis `v1 = (19*w^3 + 1, w^3)`, `v2 = (-w^3, 18*w^3 + 1)` achieves EXACT optimal
       hexagonal norm `det(v1, v2) = eNorm(v1) = eNorm(v2) = r_KSS18(w)`!
    3. Exact GLV kernel membership and Babai decomposition identity for ALL `k, c1, c2 : R`. -/
theorem universal_kss18_glv_short_basis {R : Type*} [CommRing R] (w k c1 c2 : R) :
    let r := rKSS18 w
    let lam := lamKSS18 w
    let v1a := 19 * w ^ 3 + 1
    let v1b := w ^ 3
    let v2a := -w ^ 3
    let v2b := 18 * w ^ 3 + 1
    (lam ^ 2 + lam + 1 = 343 * r) ∧
    (v1a * v2b - v1b * v2a = r) ∧
    (eNorm v1a v1b = r ∧ eNorm v2a v2b = r) ∧
    (v1a + lam * v1b = r ∧ v2a + lam * v2b = 18 * r) ∧
    ((k - c1 * v1a - c2 * v2a) + lam * (-c1 * v1b - c2 * v2b) = k - (c1 + 18 * c2) * r) := by
  unfold rKSS18 lamKSS18 eNorm
  exact ⟨by ring, by ring, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, by ring⟩

end B21F_2
