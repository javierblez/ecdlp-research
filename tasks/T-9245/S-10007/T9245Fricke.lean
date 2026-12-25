import Mathlib.Tactic

/-!
# T-9245 (`ECDLP.R400.H3`): X_0(2) Fricke involution and Legendre j specialization

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.

We prove the homogeneous Fricke involution identities
`(4096 v + 16 u)^3 = 4096 (u + 256 v)^3` and
`(4096 v + 256 u)^3 = 4096^2 (u + 16 v)^3`
(swapping the two X_0(2) j-coordinates under `tau -> 4096/tau`),
and the exact Legendre specialization `tau = -256 lam (1 - lam)`:
`(tau + 256)^3 = 256^3 (lam^2 - lam + 1)^3` and
`tau^2 = 256^2 lam^2 (1 - lam)^2`.
-/

namespace ECDLP.R400

/-- Legendre specialization parameter `tau = -256 lam (1 - lam)`. -/
def frickeTau {R : Type*} [CommRing R] (lam : R) : R :=
  -256 * lam * (1 - lam)

/-- The two `X_0(2)` j-coordinates `j1(tau) = (tau+256)^3/tau^2`. -/
def frickeJ1 {K : Type*} [Field K] (tau : K) : K :=
  (tau + 256) ^ 3 / tau ^ 2

/-- The second `X_0(2)` j-coordinate `j2(tau) = (tau+16)^3/tau`. -/
def frickeJ2 {K : Type*} [Field K] (tau : K) : K :=
  (tau + 16) ^ 3 / tau

/-- **`ECDLP.R400.H3`**: over any commutative ring:
1. homogeneous Fricke identity `(4096v+16u)^3 = 4096(u+256v)^3`;
2. homogeneous Fricke identity `(4096v+256u)^3 = 4096^2(u+16v)^3`;
3. Legendre specialization identities for `tau = -256 lam (1-lam)`:
   `(tau+256)^3 = 256^3(lam^2-lam+1)^3` and
   `tau^2 = 256^2 lam^2 (1-lam)^2`. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ u v : R, (4096 * v + 16 * u) ^ 3 = 4096 * (u + 256 * v) ^ 3) ∧
    (∀ u v : R,
      (4096 * v + 256 * u) ^ 3 = 4096 ^ 2 * (u + 16 * v) ^ 3) ∧
    (∀ lam : R,
      (frickeTau lam + 256) ^ 3 = 256 ^ 3 * (lam ^ 2 - lam + 1) ^ 3 ∧
      frickeTau lam ^ 2 = 256 ^ 2 * lam ^ 2 * (1 - lam) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    ring
  · intro u v
    ring
  · intro lam
    constructor
    · simp only [frickeTau]
      ring
    · simp only [frickeTau]
      ring

/-- Field-level Fricke swap: under `tau -> 4096/tau`, the two X_0(2)
j-coordinates swap, `j1(4096/tau) = j2(tau)` and
`j2(4096/tau) = j1(tau)`. -/
theorem H3_fricke_swap {K : Type*} [Field K] [CharZero K]
    (tau : K) (htau : tau ≠ 0) :
    frickeJ1 (4096 / tau) = frickeJ2 tau ∧
    frickeJ2 (4096 / tau) = frickeJ1 tau := by
  have h4096 : (4096 : K) ≠ 0 := by norm_num
  constructor
  · unfold frickeJ1 frickeJ2
    field_simp [htau, h4096]
    ring
  · unfold frickeJ1 frickeJ2
    field_simp [htau, h4096]
    ring

end ECDLP.R400
