import Mathlib.Tactic

/-!
# T-8302 companion: LSAG elliptic-curve ring-signature closure completeness

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R364`.

Proves `ECDLP.R364.H1`: whenever `r ∣ (s0 - (α - c0 * x0))`, both
`r ∣ ((s0 + c0 * x0) - α)` and `r ∣ ((s0 * h + c0 * (x0 * h)) - α * h)` hold.

Companion theorems lift this divisibility into any `AddCommGroup G` of exponent
dividing `r` (modeling an order-`r` elliptic-curve subgroup) to prove exact
LSAG ring-closure verification completeness:
  `s0 • G_pt + c0 • (x0 • G_pt) = α • G_pt` and
  `s0 • H_pt + c0 • (x0 • H_pt) = α • H_pt`,
together with key-image linkability invariance.
-/

namespace ECDLP.R364

/-- **T-8302 target theorem `ECDLP.R364.H1`**: closing-response congruence
`r ∣ (s0 - (α - c0 * x0))` implies exact generator-side and key-image-side
closure congruences modulo `r`. -/
theorem H1 (r s0 α c0 x0 h : ℤ)
    (hclose : r ∣ (s0 - (α - c0 * x0))) :
    r ∣ ((s0 + c0 * x0) - α) ∧
    r ∣ ((s0 * h + c0 * (x0 * h)) - α * h) := by
  rcases hclose with ⟨q, hq⟩
  refine ⟨⟨q, ?_⟩, ⟨q * h, ?_⟩⟩
  · linear_combination hq
  · linear_combination h * hq

/-- Ring-generic version of `H1` over any commutative ring `R`. -/
theorem lsag_closure_congruence_ring {R : Type*} [CommRing R] (r s0 α c0 x0 h : R)
    (hclose : r ∣ (s0 - (α - c0 * x0))) :
    r ∣ ((s0 + c0 * x0) - α) ∧
    r ∣ ((s0 * h + c0 * (x0 * h)) - α * h) := by
  rcases hclose with ⟨q, hq⟩
  refine ⟨⟨q, ?_⟩, ⟨q * h, ?_⟩⟩
  · linear_combination hq
  · linear_combination h * hq

/-- Helper: if `r • Q = 0` in an `AddCommGroup` and `r ∣ (a - b)`, then `a • Q = b • Q`. -/
theorem zsmul_eq_of_dvd_sub {G : Type*} [AddCommGroup G] (r a b : ℤ) (Q : G)
    (hord : r • Q = 0) (hdvd : r ∣ (a - b)) :
    a • Q = b • Q := by
  rcases hdvd with ⟨q, hq⟩
  have ha : a = b + q * r := by linarith
  rw [ha, add_zsmul, mul_zsmul, hord, smul_zero, add_zero]

/-- Group-level LSAG closure completeness in any `AddCommGroup G`:
given basepoint `G_pt` and key-image base `H_pt` of order dividing `r`,
public key `P0 = x0 • G_pt`, key image `I = x0 • H_pt`, and closing response
`s0 ≡ α - c0 * x0 (mod r)`, verification reproduces both nonce commitments
`L0 = α • G_pt` and `R0 = α • H_pt` identically. -/
theorem lsag_group_closure_complete {G : Type*} [AddCommGroup G]
    (r s0 α c0 x0 : ℤ) (G_pt H_pt : G)
    (hG : r • G_pt = 0)
    (hH : r • H_pt = 0)
    (hclose : r ∣ (s0 - (α - c0 * x0))) :
    let P0 : G := x0 • G_pt
    let I : G := x0 • H_pt
    s0 • G_pt + c0 • P0 = α • G_pt ∧
    s0 • H_pt + c0 • I = α • H_pt := by
  intro P0 I
  have h1 := (H1 r s0 α c0 x0 1 hclose).1
  constructor
  · dsimp only [P0]
    rw [← mul_zsmul, ← add_zsmul]
    exact zsmul_eq_of_dvd_sub r (s0 + c0 * x0) α G_pt hG h1
  · dsimp only [I]
    rw [← mul_zsmul, ← add_zsmul]
    exact zsmul_eq_of_dvd_sub r (s0 + c0 * x0) α H_pt hH h1

/-- Key-image linkability: two signatures produced by the same secret key `x0`
(or congruent keys `x0 ≡ x1 (mod r)`) with the same hash-to-curve base `H_pt`
of order dividing `r` always yield the identical key image `I`. -/
theorem lsag_key_image_linkable {G : Type*} [AddCommGroup G]
    (r x0 x1 : ℤ) (H_pt : G)
    (hH : r • H_pt = 0)
    (hcong : r ∣ (x0 - x1)) :
    x0 • H_pt = x1 • H_pt :=
  zsmul_eq_of_dvd_sub r x0 x1 H_pt hH hcong

end ECDLP.R364
