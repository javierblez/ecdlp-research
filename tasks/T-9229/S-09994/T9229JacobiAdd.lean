import Mathlib.Tactic

/-!
# T-9229 (`ECDLP.R399.H1`): Unified Jacobi Intersection Addition Preserving Both Quadrics

Formalizes over an arbitrary `[CommRing R]` for the Jacobi intersection curve
`J_a : s^2 + c^2 = 1, a * s^2 + d^2 = 1`:
- `jacS = s1*c2*d2 + s2*c1*d1`
- `jacC = c1*c2 - s1*d1*s2*d2`
- `jacE = d1*d2 - a*s1*c1*s2*c2`
- `jacD = 1 - a*s1^2*s2^2`
and proves `ECDLP.R399.H1`:
1. Cleared-denominator preservation of both quadrics: `S^2 + C^2 = D^2` and `a * S^2 + E^2 = D^2`;
2. Two-sided additive identity `(0, 1, 1)`;
3. Exact inverse cancellation `P + (-P)` for `-P = (-s, c, d)` (`S = 0`, `C = D`, `E = D`);
4. Exact commutativity of `(S, C, E, D)`.
-/

namespace ECDLP.R399

/-- Unified Jacobi addition numerator `S = s1*c2*d2 + s2*c1*d1`. -/
def jacS {R : Type*} [CommRing R] (s1 c1 d1 s2 c2 d2 : R) : R :=
  s1 * c2 * d2 + s2 * c1 * d1

/-- Unified Jacobi addition numerator `C = c1*c2 - s1*d1*s2*d2`. -/
def jacC {R : Type*} [CommRing R] (s1 c1 d1 s2 c2 d2 : R) : R :=
  c1 * c2 - s1 * d1 * s2 * d2

/-- Unified Jacobi addition numerator `E = d1*d2 - a*s1*c1*s2*c2`. -/
def jacE {R : Type*} [CommRing R] (a s1 c1 d1 s2 c2 d2 : R) : R :=
  d1 * d2 - a * s1 * c1 * s2 * c2

/-- Unified Jacobi addition denominator `D = 1 - a*s1^2*s2^2`. -/
def jacD {R : Type*} [CommRing R] (a s1 s2 : R) : R :=
  1 - a * s1 ^ 2 * s2 ^ 2

/-- First quadric preservation `S^2 + C^2 = D^2` over any `[CommRing R]`. -/
theorem jac_preserves_quadric1 {R : Type*} [CommRing R]
    (a s1 c1 d1 s2 c2 d2 : R)
    (hc1 : s1 ^ 2 + c1 ^ 2 = 1) (hd1 : a * s1 ^ 2 + d1 ^ 2 = 1)
    (hc2 : s2 ^ 2 + c2 ^ 2 = 1) (hd2 : a * s2 ^ 2 + d2 ^ 2 = 1) :
    jacS s1 c1 d1 s2 c2 d2 ^ 2 + jacC s1 c1 d1 s2 c2 d2 ^ 2 =
      jacD a s1 s2 ^ 2 := by
  have h1 : c1 ^ 2 + s1 ^ 2 * d2 ^ 2 = jacD a s1 s2 := by
    simp only [jacD]
    linear_combination hc1 + s1 ^ 2 * hd2
  have h2 : c2 ^ 2 + s2 ^ 2 * d1 ^ 2 = jacD a s1 s2 := by
    simp only [jacD]
    linear_combination hc2 + s2 ^ 2 * hd1
  have hfac :
      jacS s1 c1 d1 s2 c2 d2 ^ 2 + jacC s1 c1 d1 s2 c2 d2 ^ 2 =
        (c2 ^ 2 + s2 ^ 2 * d1 ^ 2) * (c1 ^ 2 + s1 ^ 2 * d2 ^ 2) := by
    simp only [jacS, jacC]
    ring
  rw [hfac, h1, h2, sq]

/-- Second quadric preservation `a * S^2 + E^2 = D^2` over any `[CommRing R]`. -/
theorem jac_preserves_quadric2 {R : Type*} [CommRing R]
    (a s1 c1 d1 s2 c2 d2 : R)
    (hc1 : s1 ^ 2 + c1 ^ 2 = 1) (hd1 : a * s1 ^ 2 + d1 ^ 2 = 1)
    (hc2 : s2 ^ 2 + c2 ^ 2 = 1) (hd2 : a * s2 ^ 2 + d2 ^ 2 = 1) :
    a * jacS s1 c1 d1 s2 c2 d2 ^ 2 + jacE a s1 c1 d1 s2 c2 d2 ^ 2 =
      jacD a s1 s2 ^ 2 := by
  have h1 : d2 ^ 2 + a * s2 ^ 2 * c1 ^ 2 = jacD a s1 s2 := by
    simp only [jacD]
    linear_combination hd2 + a * s2 ^ 2 * hc1
  have h2 : d1 ^ 2 + a * s1 ^ 2 * c2 ^ 2 = jacD a s1 s2 := by
    simp only [jacD]
    linear_combination hd1 + a * s1 ^ 2 * hc2
  have hfac :
      a * jacS s1 c1 d1 s2 c2 d2 ^ 2 + jacE a s1 c1 d1 s2 c2 d2 ^ 2 =
        (d2 ^ 2 + a * s2 ^ 2 * c1 ^ 2) * (d1 ^ 2 + a * s1 ^ 2 * c2 ^ 2) := by
    simp only [jacS, jacE]
    ring
  rw [hfac, h1, h2, sq]

/-- Exact two-sided identity `(0, 1, 1)` for unified Jacobi addition. -/
theorem jac_identity {R : Type*} [CommRing R] (a s c d : R) :
    (jacS s c d 0 1 1 = s ∧ jacC s c d 0 1 1 = c ∧
      jacE a s c d 0 1 1 = d ∧ jacD a s 0 = 1) ∧
    (jacS 0 1 1 s c d = s ∧ jacC 0 1 1 s c d = c ∧
      jacE a 0 1 1 s c d = d ∧ jacD a 0 s = 1) := by
  simp only [jacS, jacC, jacE, jacD]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

/-- Exact inverse cancellation `P + (-P)` for `-P = (-s, c, d)` on `J_a`:
`S = 0`, `C = D`, `E = D`, and `(-s, c, d)` preserves both quadrics. -/
theorem jac_inverse_cancel {R : Type*} [CommRing R]
    (a s c d : R) (hc : s ^ 2 + c ^ 2 = 1) (hd : a * s ^ 2 + d ^ 2 = 1) :
    ((-s) ^ 2 + c ^ 2 = 1 ∧ a * (-s) ^ 2 + d ^ 2 = 1) ∧
    jacS s c d (-s) c d = 0 ∧
    jacC s c d (-s) c d = jacD a s (-s) ∧
    jacE a s c d (-s) c d = jacD a s (-s) := by
  simp only [jacS, jacC, jacE, jacD]
  refine ⟨⟨by linear_combination hc, by linear_combination hd⟩, by ring, ?_, ?_⟩
  · linear_combination hc + s ^ 2 * hd
  · linear_combination hd + a * s ^ 2 * hc

/-- Exact commutativity of all four unified Jacobi addition components. -/
theorem jac_comm {R : Type*} [CommRing R] (a s1 c1 d1 s2 c2 d2 : R) :
    jacS s1 c1 d1 s2 c2 d2 = jacS s2 c2 d2 s1 c1 d1 ∧
    jacC s1 c1 d1 s2 c2 d2 = jacC s2 c2 d2 s1 c1 d1 ∧
    jacE a s1 c1 d1 s2 c2 d2 = jacE a s2 c2 d2 s1 c1 d1 ∧
    jacD a s1 s2 = jacD a s2 s1 := by
  simp only [jacS, jacC, jacE, jacD]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **`ECDLP.R399.H1`**: Over an arbitrary `[CommRing R]`, unified Jacobi intersection
addition preserves both quadrics (`S^2 + C^2 = D^2` and `a*S^2 + E^2 = D^2`), has exact
identity `(0, 1, 1)`, and satisfies exact inverse cancellation `P + (-P)` (`S = 0`, `C = E = D`). -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ a s1 c1 d1 s2 c2 d2 : R,
      s1 ^ 2 + c1 ^ 2 = 1 → a * s1 ^ 2 + d1 ^ 2 = 1 →
      s2 ^ 2 + c2 ^ 2 = 1 → a * s2 ^ 2 + d2 ^ 2 = 1 →
      jacS s1 c1 d1 s2 c2 d2 ^ 2 + jacC s1 c1 d1 s2 c2 d2 ^ 2 = jacD a s1 s2 ^ 2 ∧
      a * jacS s1 c1 d1 s2 c2 d2 ^ 2 + jacE a s1 c1 d1 s2 c2 d2 ^ 2 = jacD a s1 s2 ^ 2) ∧
    (∀ a s c d : R,
      (jacS s c d 0 1 1 = s ∧ jacC s c d 0 1 1 = c ∧
        jacE a s c d 0 1 1 = d ∧ jacD a s 0 = 1) ∧
      (jacS 0 1 1 s c d = s ∧ jacC 0 1 1 s c d = c ∧
        jacE a 0 1 1 s c d = d ∧ jacD a 0 s = 1)) ∧
    (∀ a s c d : R,
      s ^ 2 + c ^ 2 = 1 → a * s ^ 2 + d ^ 2 = 1 →
      jacS s c d (-s) c d = 0 ∧
      jacC s c d (-s) c d = jacD a s (-s) ∧
      jacE a s c d (-s) c d = jacD a s (-s)) :=
  ⟨fun a s1 c1 d1 s2 c2 d2 hc1 hd1 hc2 hd2 =>
      ⟨jac_preserves_quadric1 a s1 c1 d1 s2 c2 d2 hc1 hd1 hc2 hd2,
       jac_preserves_quadric2 a s1 c1 d1 s2 c2 d2 hc1 hd1 hc2 hd2⟩,
   fun a s c d => jac_identity a s c d,
   fun a s c d hc hd =>
      let ⟨_, hs, hc', he'⟩ := jac_inverse_cancel a s c d hc hd
      ⟨hs, hc', he'⟩⟩

end ECDLP.R399
