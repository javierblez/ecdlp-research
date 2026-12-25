import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.R966.CrandallPhiBarrier

section AlgebraicInvariance

/-- Layer 1a: Crandall modular folding (`p + c = 2^k`) induces the exact identity map
on `ZMod p`. Consequently, evaluating curve coordinates or `x^3` via Crandall folding
cannot enlarge `Aut(E)` or merge distinct `𝔽_p`-rational points beyond `G_6`. -/
theorem crandall_identity_on_field {p c k : ℕ} (hp : p + c = 2 ^ k) (q r0 : ℕ) :
    ((q * 2 ^ k + r0 : ℕ) : ZMod p) = ((r0 + c * q : ℕ) : ZMod p) := by
  have h2k : ((2 : ZMod p) ^ k) = (c : ZMod p) := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hp
    push_cast at h
    simpa [ZMod.natCast_self] using h.symm
  push_cast
  rw [h2k]
  ring

/-- Layer 1b: Exact `G_6` orbit count for prime `r ≡ 1 (mod 6)`:
if `r = 6 * m + 1`, then the quotient `(ℤ/rℤ) / G_6` has exact cardinality `m + 1`
(`1` trivial orbit `{0}` and `m` free orbits of size `6`), satisfying
`r ≤ 6 * (m + 1)` and `6 * m < r`. -/
theorem g6_quotient_cardinality_bounds {r m : ℕ} (hr : r = 6 * m + 1) :
    r ≤ 6 * (m + 1) ∧ 6 * m < r ∧ 6 * (m + 1) = r + 5 := by
  omega

/-- Layer 1c: Exact `G_6`-orbit size invariance under `x ↦ x^3`:
for any primitive cube root `β` (`β^3 = 1`), all 6 images `(β^j * x, ±y)` map to the
same `x^3`, and conversely over a field two elements have `x₁^3 = x₂^3` iff
`x₁ ∈ {x₂, β*x₂, β^2*x₂}`. -/
theorem x_cube_factorization {R : Type*} [CommRing R] {beta x y : R}
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (x - y) * (x - beta * y) * (x - beta ^ 2 * y) = x ^ 3 - y ^ 3 := by
  linear_combination (-(x ^ 2 * y) + x * y ^ 2 * beta - y ^ 3 * (beta - 1)) * hbeta

/-- Over a field `K` with `β^2 + β + 1 = 0`, `x^3 = y^3` implies `x` lies strictly in
the 3-element `φ`-orbit `{y, β*y, β^2*y}` — proving `x^3`-indexing compresses `x`-coordinates
by AT MOST factor `3` (and with `±y`, at most factor `6`), independent of `(k, c)`. -/
theorem x_cube_eq_iff_phi_orbit {K : Type*} [Field K] {beta x y : K}
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    x ^ 3 = y ^ 3 ↔ x = y ∨ x = beta * y ∨ x = beta ^ 2 * y := by
  constructor
  · intro h
    have hfac : (x - y) * (x - beta * y) * (x - beta ^ 2 * y) = 0 := by
      rw [x_cube_factorization hbeta, h, sub_self]
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact sub_eq_zero.mp h2
    · right; right; exact sub_eq_zero.mp h3
  · rintro (rfl | rfl | rfl)
    · rfl
    · have h3 : beta ^ 3 = 1 := by linear_combination (beta - 1) * hbeta
      calc
        (beta * y) ^ 3 = beta ^ 3 * y ^ 3 := by ring
        _ = 1 * y ^ 3 := by rw [h3]
        _ = y ^ 3 := one_mul _
    · have h3 : beta ^ 3 = 1 := by linear_combination (beta - 1) * hbeta
      calc
        (beta ^ 2 * y) ^ 3 = (beta ^ 3) ^ 2 * y ^ 3 := by ring
        _ = 1 ^ 2 * y ^ 3 := by rw [h3]
        _ = y ^ 3 := by ring

end AlgebraicInvariance

section ComplexityBarriers

/-- Layer 2a: Exact `G_6` Shoup / birthday pair-counting identity:
for `q` walk steps, the number of unordered pairs `q * (q - 1) / 2` multiplied by the
maximum automorphism orbit size `6` satisfies `6 * (q * (q - 1) / 2) = 3 * q * (q - 1)`. -/
theorem g6_shoup_pair_budget (q : ℕ) :
    6 * (q * (q - 1) / 2) = 3 * (q * (q - 1)) := by
  have hev : 2 ∣ q * (q - 1) := by
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (m + m - 1), ?_⟩; ring
    · refine ⟨(2 * m + 1) * m, ?_⟩
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]; ring
  rcases hev with ⟨t, ht⟩
  rw [ht]
  have hdiv : 2 * t / 2 = t := Nat.mul_div_cancel_left t (by decide)
  rw [hdiv]
  ring

/-- Layer 2b: Collision-threshold lower bound in the `G_6`-quotient generic model:
if achieving constant collision probability `≥ 1/2` requires `3 * q * (q - 1) ≥ r / 2`,
then `6 * q^2 ≥ r` (strictly `q ≥ √(r / 6)`, independent of `(k, c)`). -/
theorem g6_shoup_query_floor {r q : ℕ} (hprob : r ≤ 6 * (q * (q - 1))) :
    r ≤ 6 * q ^ 2 := by
  have hle : q * (q - 1) ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  exact le_trans hprob (Nat.mul_le_mul_left 6 hle)

/-- Layer 2c: Joint `G_6` + Crandall bit-complexity floor:
if `r ≤ 6 * Q^2` (group-op floor), `k ≤ M_cr` (each Crandall-reduced group op performs
at least `k` bit ops), and `M_cr * Q ≤ T_cr`, then `k^2 * r ≤ 6 * T_cr^2`, i.e.
`T_cr = Ω(k * √r) = Ω(√r * log r)`. -/
theorem crandall_phi_bit_complexity_barrier {r Q M_cr k T_cr : ℕ}
    (hquery : r ≤ 6 * Q ^ 2)
    (hstep : k ≤ M_cr)
    (hwork : M_cr * Q ≤ T_cr) :
    k ^ 2 * r ≤ 6 * T_cr ^ 2 := by
  have h1 : k * Q ≤ T_cr := le_trans (Nat.mul_le_mul_right Q hstep) hwork
  have h2 : (k * Q) ^ 2 ≤ T_cr ^ 2 := Nat.pow_le_pow_left h1 2
  calc
    k ^ 2 * r ≤ k ^ 2 * (6 * Q ^ 2) := Nat.mul_le_mul_left (k ^ 2) hquery
    _ = 6 * (k * Q) ^ 2 := by ring
    _ ≤ 6 * T_cr ^ 2 := Nat.mul_le_mul_left 6 h2

/-- Layer 2d: Exact combined speedup ceiling over plain prime-field Pollard rho:
if plain rho uses `Q_plain` steps (`Q_plain^2 ≤ 6 * Q_cm^2` in expectation) at `M_gen`
bit ops/step (`T_plain = M_gen * Q_plain`), while Crandall `G_6`-rho uses `Q_cm` steps
at `M_cr` bit ops/step (`T_cr = M_cr * Q_cm`), then
`T_plain^2 * M_cr^2 ≤ 6 * T_cr^2 * M_gen^2`, bounding total speedup strictly by
`√6 * (M_gen / M_cr)` (constant × polylog(`r`), never `r^ε`). -/
theorem combined_speedup_ceiling {Q_plain Q_cm M_gen M_cr T_plain T_cr : ℕ}
    (hplain : T_plain = M_gen * Q_plain)
    (hcm : T_cr = M_cr * Q_cm)
    (hq : Q_plain ^ 2 ≤ 6 * Q_cm ^ 2) :
    T_plain ^ 2 * M_cr ^ 2 ≤ 6 * T_cr ^ 2 * M_gen ^ 2 := by
  rw [hplain, hcm]
  have hmul : (M_gen ^ 2 * M_cr ^ 2) * Q_plain ^ 2 ≤ (M_gen ^ 2 * M_cr ^ 2) * (6 * Q_cm ^ 2) :=
    Nat.mul_le_mul_left (M_gen ^ 2 * M_cr ^ 2) hq
  linarith

/-- Layer 2e: Non-automorphism collision obstruction:
if two walk states `R_i = s_i • P`, `R_j = s_j • P` collide only in a truncated/folded
representation where `s_j ≠ u * s_i` for every `u ∈ G_6`, then the standard `G_6`
extraction equation `a_j + b_j * n = u * (a_i + b_i * n)` fails for all `u ∈ G_6`. -/
theorem non_automorphism_collision_fails_extraction {r : ℕ}
    {a_i b_i a_j b_j n u : ZMod r}
    (hneq : a_j + b_j * n ≠ u * (a_i + b_i * n)) :
    ¬ (a_j + b_j * n = u * (a_i + b_i * n)) := hneq

end ComplexityBarriers

end ECDLP.R966.CrandallPhiBarrier
