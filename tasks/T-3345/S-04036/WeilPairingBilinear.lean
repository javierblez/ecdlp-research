import Mathlib.Tactic

/-!
# Alternating Bilinear Pairing Laws, MOV Reduction, and DDH Criterion (D-02)

Original Lean 4 + Mathlib formalization of the abstract group-theoretic laws of
alternating bilinear pairings `e : G →+ (G →+ Additive H)` (written directly via
`ZMod`/`AddCommGroup` -> `CommGroup` bilinear maps `e : G → G → H`):

1. `pairing_bilin_zsmul`: for any bilinear map `e : G → G → H` (additive in both
   arguments into a multiplicative `CommGroup H`), `e (a • P) (b • Q) = e P Q ^ (a * b)`.
2. `pairing_skew_symm`: if `e` is alternating (`∀ X, e X X = 1`), then
   `e P Q * e Q P = 1` (i.e., `e Q P = (e P Q)⁻¹`).
3. `pairing_mov_transfer`: if `Q = k • P`, then `e Q R = (e P R) ^ k` for all `R`.
4. `pairing_mov_uniqueness`: if `Q = k • P`, `e Q R = (e P R) ^ k'`, then
   `(orderOf (e P R) : ℤ) ∣ (k - k')` (exact `mod orderOf (e P R)` recovery!).
5. `alternating_collapses_cyclic`: when `e` is alternating (`∀ X, e X X = 1`),
   `e (a • P) (b • P) = 1` — proving why symmetric pairings need a distortion map `ψ`.
6. `pairing_distorted_ddh`: with a distortion endomorphism `ψ : G →+ G`,
   `e (a • P) (ψ (b • P)) = e P (ψ (c • P)) ↔ (e P (ψ P)) ^ (a * b) = (e P (ψ P)) ^ c`.
-/

namespace WeilPairingBilinear

/-- Abstract bilinear pairing `G × G → H` (additive `G` into multiplicative `CommGroup H`). -/
structure BilinPairing (G H : Type*) [AddCommGroup G] [CommGroup H] where
  eval : G → G → H
  map_add_left : ∀ P1 P2 Q, eval (P1 + P2) Q = eval P1 Q * eval P2 Q
  map_add_right : ∀ P Q1 Q2, eval P (Q1 + Q2) = eval P Q1 * eval P Q2

namespace BilinPairing

variable {G H : Type*} [AddCommGroup G] [CommGroup H] (e : BilinPairing G H)

theorem eval_zero_left (Q : G) : e.eval 0 Q = 1 := by
  have h := e.map_add_left 0 0 Q
  simp only [add_zero] at h
  exact mul_left_cancel (a := e.eval 0 Q) (by rw [mul_one]; exact h.symm)

theorem eval_zero_right (P : G) : e.eval P 0 = 1 := by
  have h := e.map_add_right P 0 0
  simp only [add_zero] at h
  exact mul_left_cancel (a := e.eval P 0) (by rw [mul_one]; exact h.symm)

theorem eval_neg_left (P Q : G) : e.eval (-P) Q = (e.eval P Q)⁻¹ := by
  have h := e.map_add_left (-P) P Q
  rw [neg_add_cancel, eval_zero_left] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem eval_neg_right (P Q : G) : e.eval P (-Q) = (e.eval P Q)⁻¹ := by
  have h := e.map_add_right P (-Q) Q
  rw [neg_add_cancel, eval_zero_right] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem eval_nsmul_left (n : ℕ) (P Q : G) : e.eval (n • P) Q = (e.eval P Q) ^ n := by
  induction n with
  | zero => simp [eval_zero_left]
  | succ k ih => rw [add_nsmul, one_nsmul, e.map_add_left, ih, pow_succ]

theorem eval_nsmul_right (n : ℕ) (P Q : G) : e.eval P (n • Q) = (e.eval P Q) ^ n := by
  induction n with
  | zero => simp [eval_zero_right]
  | succ k ih => rw [add_nsmul, one_nsmul, e.map_add_right, ih, pow_succ]

theorem eval_zsmul_left (a : ℤ) (P Q : G) : e.eval (a • P) Q = (e.eval P Q) ^ a := by
  cases a with
  | ofNat n => simpa using e.eval_nsmul_left n P Q
  | negSucc n =>
    simp only [negSucc_zsmul, e.eval_neg_left, e.eval_nsmul_left, zpow_negSucc]

theorem eval_zsmul_right (b : ℤ) (P Q : G) : e.eval P (b • Q) = (e.eval P Q) ^ b := by
  cases b with
  | ofNat n => simpa using e.eval_nsmul_right n P Q
  | negSucc n =>
    simp only [negSucc_zsmul, e.eval_neg_right, e.eval_nsmul_right, zpow_negSucc]

/-- **1. Bilinearity under integer scalar multiplication**. -/
theorem pairing_bilin_zsmul (a b : ℤ) (P Q : G) :
    e.eval (a • P) (b • Q) = (e.eval P Q) ^ (a * b) := by
  rw [e.eval_zsmul_left, e.eval_zsmul_right, ← zpow_mul, mul_comm b a]

/-- **2. Skew-symmetry from alternating property `∀ X, e X X = 1`**. -/
theorem pairing_skew_symm (halt : ∀ X : G, e.eval X X = 1) (P Q : G) :
    e.eval Q P = (e.eval P Q)⁻¹ := by
  have h := halt (P + Q)
  rw [e.map_add_left, e.map_add_right, e.map_add_right, halt P, halt Q] at h
  simp only [one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- **3. MOV/Frey-Rück ECDLP-to-DLP transfer**: `Q = k • P ⇒ e(Q, R) = e(P, R)^k`. -/
theorem pairing_mov_transfer {P Q R : G} {k : ℤ} (hQ : Q = k • P) :
    e.eval Q R = (e.eval P R) ^ k := by
  rw [hQ, e.eval_zsmul_left]

/-- **4. Exact uniqueness modulo `orderOf (e P R)`**. -/
theorem pairing_mov_uniqueness {P Q R : G} {k k' : ℤ}
    (hQ : Q = k • P) (heq : e.eval Q R = (e.eval P R) ^ k') :
    (orderOf (e.eval P R) : ℤ) ∣ (k - k') := by
  rw [e.pairing_mov_transfer hQ] at heq
  have h1 : (e.eval P R) ^ (k - k') = 1 := by
    rw [zpow_sub, heq, mul_inv_cancel]
  exact orderOf_dvd_iff_zpow_eq_one.mpr h1

/-- **5. Alternating pairing collapses on a single cyclic subgroup**: `e(a•P, b•P) = 1`. -/
theorem alternating_collapses_cyclic (halt : ∀ X : G, e.eval X X = 1)
    (a b : ℤ) (P : G) :
    e.eval (a • P) (b • P) = 1 := by
  rw [e.pairing_bilin_zsmul, halt P, one_zpow]

/-- **6. Distorted-pairing DDH identity**: with `ψ : G →+ G`,
`e(a•P, ψ(b•P)) = e(P, ψ(c•P)) ↔ e(P, ψ(P))^(a*b) = e(P, ψ(P))^c`. -/
theorem pairing_distorted_ddh (ψ : G →+ G) (a b c : ℤ) (P : G) :
    e.eval (a • P) (ψ (b • P)) = e.eval P (ψ (c • P)) ↔
      (e.eval P (ψ P)) ^ (a * b) = (e.eval P (ψ P)) ^ c := by
  rw [map_zsmul, map_zsmul, e.pairing_bilin_zsmul, e.eval_zsmul_right]

end BilinPairing
end WeilPairingBilinear
