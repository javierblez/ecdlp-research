import Mathlib.Tactic

/-!
# T-9435 (`ECDLP.R970J0.H3`): Order-6 Eisenstein Unit Rotation Norm-Preservation and Period 6

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R970J0` closing Wave R970 on `T-0104`:
1. Order-6 Eisenstein unit rotation `rot (a, b) = (b, b - a)` (multiplication by `-ω` in `ℤ[ω]`).
2. Exact reduction contract `ECDLP.R970J0.H3`: `N(b, b - a) = N(a, b)` and `rot^[6] (a, b) = (a, b)`.
3. Inductive norm preservation for all `k : ℕ`, `rot^[3] (a, b) = (-a, -b)`, explicit two-sided
   inverse `rotInv = rot^[5]`, `ℤ`-linearity, determinant preservation `det(rot v1, rot v2) = det(v1, v2)`,
   exact period 6 on every nonzero `(a, b) ≠ (0, 0)` (no fixed points for `k ∈ {1,2,3,4,5}`),
   GLV kernel lattice preservation, and 6-orbit zero sum.
-/

namespace ECDLP.R970J0

/-- Eisenstein norm `N(a, b) = a^2 - a*b + b^2`. -/
def eisNorm (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- Order-6 Eisenstein unit rotation `rot (a, b) = (b, b - a)`, corresponding to
multiplication by `-ω` in `ℤ[ω]` (where `ω^2 + ω + 1 = 0`). -/
def rot (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, p.2 - p.1)

/-- Explicit inverse rotation `rotInv (a, b) = (a - b, a)`, corresponding to
multiplication by `-ω^2 = 1 + ω`. -/
def rotInv (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 - p.2, p.1)

/-- Unconditional `[CommRing R]` norm preservation under `(a, b) ↦ (b, b - a)`. -/
theorem rot_norm_commRing {R : Type*} [CommRing R] (a b : R) :
    b ^ 2 - b * (b - a) + (b - a) ^ 2 = a ^ 2 - a * b + b ^ 2 := by
  ring

/-- Norm preservation of `rot` on `ℤ × ℤ`: `N(b, b - a) = N(a, b)`. -/
theorem rot_norm_eq (a b : ℤ) :
    eisNorm b (b - a) = eisNorm a b := by
  unfold eisNorm
  ring

/-- Explicit formulas for iterates `rot^[1]` through `rot^[6]`. -/
theorem rot_iterates (a b : ℤ) :
    rot^[1] (a, b) = (b, b - a) ∧
    rot^[2] (a, b) = (b - a, -a) ∧
    rot^[3] (a, b) = (-a, -b) ∧
    rot^[4] (a, b) = (-b, a - b) ∧
    rot^[5] (a, b) = (a - b, a) ∧
    rot^[6] (a, b) = (a, b) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot]; ext <;> ring)

/-- Exact period 6: `rot^[6] (a, b) = (a, b)` for all `a, b ∈ ℤ`. -/
theorem rot_pow_six (a b : ℤ) :
    rot^[6] (a, b) = (a, b) :=
  (rot_iterates a b).2.2.2.2.2

/-- Exact reduction contract `ECDLP.R970J0.H3`: for all `a, b ∈ ℤ`,
`N(b, b - a) = N(a, b)` and `rot^[6] (a, b) = (a, b)`. -/
theorem H3 (a b : ℤ) :
    eisNorm b (b - a) = eisNorm a b ∧ rot^[6] (a, b) = (a, b) :=
  ⟨rot_norm_eq a b, rot_pow_six a b⟩

/-- Explicit unfolded form of `ECDLP.R970J0.H3`. -/
theorem H3_explicit (a b : ℤ) :
    b ^ 2 - b * (b - a) + (b - a) ^ 2 = a ^ 2 - a * b + b ^ 2 ∧
    rot (rot (rot (rot (rot (rot (a, b)))))) = (a, b) := by
  have h := H3 a b
  simpa [eisNorm, Function.iterate_succ_apply'] using h

/-- Inductive norm invariance under every iterate `rot^[k]` (`k : ℕ`). -/
theorem rot_iter_norm (k : ℕ) (a b : ℤ) :
    eisNorm (rot^[k] (a, b)).1 (rot^[k] (a, b)).2 = eisNorm a b := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := rot_norm_eq (rot^[n] (a, b)).1 (rot^[n] (a, b)).2
    simpa [rot] using hstep.trans ih

/-- Third iterate `rot^[3]` equals exact negation `(-a, -b)`. -/
theorem rot_pow_three_eq_neg (a b : ℤ) :
    rot^[3] (a, b) = (-a, -b) :=
  (rot_iterates a b).2.2.1

/-- `rotInv` is the exact two-sided inverse of `rot` and equals `rot^[5]`. -/
theorem rot_inv_laws (a b : ℤ) :
    rot (rotInv (a, b)) = (a, b) ∧
    rotInv (rot (a, b)) = (a, b) ∧
    rotInv (a, b) = rot^[5] (a, b) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot, rotInv]; ext <;> ring)

/-- Unimodularity (determinant `+1`): `rot` preserves the signed 2×2 determinant
`a1 * b2 - b1 * a2` of any two lattice vectors. -/
theorem rot_det_preserving (a1 b1 a2 b2 : ℤ) :
    (rot (a1, b1)).1 * (rot (a2, b2)).2 - (rot (a1, b1)).2 * (rot (a2, b2)).1 =
      a1 * b2 - b1 * a2 := by
  simp [rot]
  ring

/-- `ℤ`-linearity of `rot` on `ℤ × ℤ`. -/
theorem rot_linear (c1 c2 a1 b1 a2 b2 : ℤ) :
    rot (c1 * a1 + c2 * a2, c1 * b1 + c2 * b2) =
      (c1 * (rot (a1, b1)).1 + c2 * (rot (a2, b2)).1,
       c1 * (rot (a1, b1)).2 + c2 * (rot (a2, b2)).2) := by
  simp [rot]
  ring

/-- Exact order 6 on `ℤ × ℤ \ {(0, 0)}`: no nonzero vector is fixed by `rot^[k]`
for any `k ∈ {1, 2, 3, 4, 5}`, so every nonzero Eisenstein lattice vector has an
exact 6-element `G_6` orbit. -/
theorem rot_exact_order_six (a b : ℤ) (hne : a ≠ 0 ∨ b ≠ 0) :
    rot^[1] (a, b) ≠ (a, b) ∧
    rot^[2] (a, b) ≠ (a, b) ∧
    rot^[3] (a, b) ≠ (a, b) ∧
    rot^[4] (a, b) ≠ (a, b) ∧
    rot^[5] (a, b) ≠ (a, b) := by
  rcases rot_iterates a b with ⟨h1, h2, h3, h4, h5, _⟩
  rw [h1, h2, h3, h4, h5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    rcases Prod.mk.inj heq with ⟨ha, hb⟩ <;> omega

/-- GLV kernel lattice preservation: whenever `r ∣ (lam^2 + lam + 1)` and
`r ∣ (a + b * lam)`, the rotated vector `(b, b - a)` also lies in the GLV kernel
`r ∣ (b + (b - a) * lam)`. -/
theorem rot_preserves_glv_kernel {r lam a b : ℤ}
    (hlam : r ∣ (lam ^ 2 + lam + 1))
    (hker : r ∣ (a + b * lam)) :
    r ∣ (b + (b - a) * lam) := by
  have hid : b + (b - a) * lam = b * (lam ^ 2 + lam + 1) - lam * (a + b * lam) := by ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hlam b) (dvd_mul_of_dvd_right hker lam)

/-- Zero-sum property of every 6-element `G_6` orbit under `rot`. -/
theorem rot_orbit_sum_zero (a b : ℤ) :
    (rot^[0] (a, b)).1 + (rot^[1] (a, b)).1 + (rot^[2] (a, b)).1 +
      (rot^[3] (a, b)).1 + (rot^[4] (a, b)).1 + (rot^[5] (a, b)).1 = 0 ∧
    (rot^[0] (a, b)).2 + (rot^[1] (a, b)).2 + (rot^[2] (a, b)).2 +
      (rot^[3] (a, b)).2 + (rot^[4] (a, b)).2 + (rot^[5] (a, b)).2 = 0 := by
  rcases rot_iterates a b with ⟨h1, h2, h3, h4, h5, _⟩
  simp only [Function.iterate_zero_apply, h1, h2, h3, h4, h5]
  constructor <;> ring

end ECDLP.R970J0
