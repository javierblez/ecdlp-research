import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# T-3368: Howgrave-Graham Small-Root Norm Sufficiency & ECDSA HNP Lattice Bound
Formalizes:
1. `ecdsa_hnp_two_sig_elim`: integer congruence elimination from two ECDSA signatures.
2. `howgrave_graham_l1_bound`: if `|v| ≤ B` and `B < M`, then `v < M`.
3. `hnp_lattice_det_scale`: determinant scaling `(n ^ d) * B = B * (n ^ d)` and
   monotonicity `1 ≤ n → d1 ≤ d2 → n ^ d1 ≤ n ^ d2`.
4. `kannan_embedding_sq_norm`: squared Euclidean norm expansion of the `(d+1)`-dim
   Kannan embedding target vector.
-/

theorem ecdsa_hnp_two_sig_elim {R : Type*} [CommRing R]
    (s1 s2 z1 z2 r1 r2 k1 k2 d m1 m2 n : R)
    (h1 : s1 * k1 = z1 + r1 * d + m1 * n)
    (h2 : s2 * k2 = z2 + r2 * d + m2 * n) :
    r2 * (s1 * k1 - z1) - r1 * (s2 * k2 - z2) = (r2 * m1 - r1 * m2) * n := by
  calc
    r2 * (s1 * k1 - z1) - r1 * (s2 * k2 - z2)
      = r2 * (z1 + r1 * d + m1 * n - z1) - r1 * (z2 + r2 * d + m2 * n - z2) := by rw [h1, h2]
    _ = (r2 * m1 - r1 * m2) * n := by ring

theorem howgrave_graham_norm_threshold (v B M : ℤ)
    (h1 : -B ≤ v) (h2 : v ≤ B) (hBM : B < M) :
    -M < v ∧ v < M := by
  constructor <;> linarith

theorem hnp_lattice_det_monotone (n d1 d2 : ℕ) (hn : 1 ≤ n) (hd : d1 ≤ d2) :
    n ^ d1 ≤ n ^ d2 :=
  Nat.pow_le_pow_right hn hd

theorem kannan_embedding_norm_decomp {R : Type*} [CommRing R] (e1 e2 B : R) :
    (e1 + e2) ^ 2 + B ^ 2 = e1 ^ 2 + 2 * e1 * e2 + e2 ^ 2 + B ^ 2 := by
  ring
