import Mathlib.Tactic

/-!
# T-8123: RFC 9381 ECVRF proof completeness and exponent consistency

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R352` proving:
1. `ECDLP.R352.H1`: whenever `r ∣ (s - (k + c * x))`, both
   `r ∣ ((s - c * x) - k)` and `r ∣ ((s * h - c * (x * h)) - k * h)` hold.
2. `ECDLP.R352.ecvrf_group_completeness`: in any `AddCommGroup E` with basepoint `B`
   of order dividing `r` (`r • B = 0`), public key `Y = x • B`, hashed point `H = h • B`,
   and VRF output point `Gamma = x • H`, any response `s` satisfying `r ∣ (s - (k + c * x))`
   causes the RFC 9381 verifier equations `U = s • B - c • Y` and `V = s • H - c • Gamma`
   to recover `U = k • B` and `V = k • H` identically.
3. `ECDLP.R352.ecvrf_special_soundness_int` and `ECDLP.R352.ecvrf_group_uniqueness`:
   from two accepting transcripts `(c1, s1)` and `(c2, s2)` with identical `(U, V)`
   for `(B, Y = x • B, H = h • B, Gamma = g • B)`, proves `r ∣ (c1 - c2) * (g - x * h)`
   and `((c1 - c2) * (g - x * h)) • B = 0`.
-/

namespace ECDLP.R352

/-- **T-8123 target theorem `ECDLP.R352.H1`**:
Whenever `r ∣ (s - (k + c * x))`, both `r ∣ ((s - c * x) - k)` and
`r ∣ ((s * h - c * (x * h)) - k * h)` hold. -/
theorem H1 (r s k c x h : ℤ) (hr : r ∣ (s - (k + c * x))) :
    r ∣ ((s - c * x) - k) ∧ r ∣ ((s * h - c * (x * h)) - k * h) := by
  rcases hr with ⟨q, hq⟩
  refine ⟨⟨q, by linarith⟩, ⟨q * h, ?_⟩⟩
  linear_combination h * hq

/-- RFC 9381 ECVRF group-level verification completeness in any `AddCommGroup E`:
for `r • B = 0`, `Y = x • B`, `H = h • B`, `Gamma = x • H`, and `r ∣ (s - (k + c * x))`,
the verifier points `U = s • B - c • Y` and `V = s • H - c • Gamma` satisfy
`U = k • B` and `V = k • H`. -/
theorem ecvrf_group_completeness {E : Type*} [AddCommGroup E]
    (B : E) (r s k c x h : ℤ)
    (hord : r • B = 0)
    (hr : r ∣ (s - (k + c * x))) :
    let Y : E := x • B
    let H : E := h • B
    let Gamma : E := x • H
    s • B - c • Y = k • B ∧ s • H - c • Gamma = k • H := by
  dsimp only
  have ⟨h1, h2⟩ := H1 r s k c x h hr
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  constructor
  · have hzero : (s • B - c • (x • B)) - k • B = 0 := by
      calc
        (s • B - c • (x • B)) - k • B = ((s - c * x) - k) • B := by module
        _ = (r * q1) • B := by rw [hq1]
        _ = q1 • (r • B) := by rw [mul_comm, mul_smul]
        _ = 0 := by rw [hord, smul_zero]
    exact sub_eq_zero.mp hzero
  · have hzero : (s • (h • B) - c • (x • (h • B))) - k • (h • B) = 0 := by
      calc
        (s • (h • B) - c • (x • (h • B))) - k • (h • B)
            = ((s * h - c * (x * h)) - k * h) • B := by module
        _ = (r * q2) • B := by rw [hq2]
        _ = q2 • (r • B) := by rw [mul_comm, mul_smul]
        _ = 0 := by rw [hord, smul_zero]
    exact sub_eq_zero.mp hzero

/-- Integer special-soundness congruence for ECVRF uniqueness:
if two accepting responses satisfy `r ∣ ((s1 - s2) - (c1 - c2) * x)` and
`r ∣ ((s1 - s2) * h - (c1 - c2) * g)`, then `r ∣ ((c1 - c2) * (g - x * h))`. -/
theorem ecvrf_special_soundness_int (r s1 s2 c1 c2 x h g : ℤ)
    (hU : r ∣ ((s1 - s2) - (c1 - c2) * x))
    (hV : r ∣ ((s1 - s2) * h - (c1 - c2) * g)) :
    r ∣ ((c1 - c2) * (g - x * h)) := by
  rcases hU with ⟨qU, hqU⟩
  rcases hV with ⟨qV, hqV⟩
  refine ⟨qU * h - qV, ?_⟩
  linear_combination h * hqU - hqV

/-- Group-level ECVRF uniqueness / special soundness in any `AddCommGroup E`:
if `(c1, s1)` and `(c2, s2)` reproduce the same `(U, V)` for `Y = x • B`,
`H = h • B`, and `Gamma = g • B`, then `((c1 - c2) * (g - x * h)) • B = 0`. -/
theorem ecvrf_group_uniqueness {E : Type*} [AddCommGroup E]
    (B : E) (s1 s2 c1 c2 x h g : ℤ)
    (hU : s1 • B - c1 • (x • B) = s2 • B - c2 • (x • B))
    (hV : s1 • (h • B) - c1 • (g • B) = s2 • (h • B) - c2 • (g • B)) :
    ((c1 - c2) * (g - x * h)) • B = 0 := by
  have hU0 : ((s1 - s2) - (c1 - c2) * x) • B = 0 := by
    have : (s1 • B - c1 • (x • B)) - (s2 • B - c2 • (x • B)) = 0 := sub_eq_zero.mpr hU
    calc
      ((s1 - s2) - (c1 - c2) * x) • B
          = (s1 • B - c1 • (x • B)) - (s2 • B - c2 • (x • B)) := by module
      _ = 0 := this
  have hV0 : ((s1 - s2) * h - (c1 - c2) * g) • B = 0 := by
    have : (s1 • (h • B) - c1 • (g • B)) - (s2 • (h • B) - c2 • (g • B)) = 0 := sub_eq_zero.mpr hV
    calc
      ((s1 - s2) * h - (c1 - c2) * g) • B
          = (s1 • (h • B) - c1 • (g • B)) - (s2 • (h • B) - c2 • (g • B)) := by module
      _ = 0 := this
  calc
    ((c1 - c2) * (g - x * h)) • B
        = h • (((s1 - s2) - (c1 - c2) * x) • B) - ((s1 - s2) * h - (c1 - c2) * g) • B := by module
    _ = h • (0 : E) - 0 := by rw [hU0, hV0]
    _ = 0 := by simp

end ECDLP.R352
