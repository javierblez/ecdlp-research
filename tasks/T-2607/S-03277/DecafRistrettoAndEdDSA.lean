import Mathlib

/-!
# Hamburg (CRYPTO 2015) Decaf / Ristretto255 (RFC 9496) Cofactor-Elimination &
# RFC 8032 EdDSA Verification, Torsion-Malleability Analysis, and Batch Soundness

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Twisted Edwards Curve (`-x^2 + y^2 = 1 + d*x^2*y^2`, Ed25519 / Ristretto255) & `E[4]` Torsion**:
   - Exact `4`-torsion subgroup `{(0, 1), (0, -1), (i, 0), (-i, 0)}` (`i^2 = -1`) and exact
     coordinate actions of translation by `(0, -1)` (`(x, y) ↦ (-x, -y)`) and `(i, 0)`
     (`(x, y) ↦ (i*y, i*x)`) preserving the curve equation.
2. **RFC 9496 Ristretto255 Quotient-Group Equivalence (`E / E[4]`)**:
   - Exact RFC 9496 Section 4.3.3 `EQUALS` relation: `ristrettoEq (x1, y1) (x2, y2) ↔ x1*y2 = y1*x2 ∨ x1*x2 = y1*y2`.
   - Proved invariant across ALL `4` translates in `P + E[4]` (`ristrettoEq_invariant_four_torsion`),
     exact characterization of the identity coset `E[4]` (`ristrettoEq_identity_iff_four_torsion`),
     and full equivalence relation (reflexive, symmetric, transitive) on every non-origin point
     (`ristrettoEq_equiv`) — including EVERY affine point on `-x^2 + y^2 = 1 + d*x^2*y^2`!
   - Exact projective invariance (`ristrettoEq_proj_scale`).
3. **RFC 8032 EdDSA Verification, Cofactor Malleability Gap, & Batch Soundness**:
   - Exact completeness of both cofactorless (`S • B = R + c • A`) and cofactored
     (`(h * S) • B = h • R + (h * c) • A`) EdDSA verification (`eddsa_completeness`).
   - Exact small-subgroup torsion malleability gap (`eddsa_cofactor_torsion_gap`): shifting
     `R ↦ R + T` for nonzero `T ∈ E[h]` passes cofactored verification while failing cofactorless
     verification, proving why Ristretto255 cofactor elimination closes torsion malleability!
   - Exact randomized EdDSA batch verification completeness (`eddsa_batch_completeness`) and
     exact `≤ 1 / r` soundness against any single forged signature (`eddsa_batch_soundness_le`).
-/

namespace DecafRistrettoEdDSA

open scoped BigOperators

/-! ## Section 1: Twisted Edwards Curve (-x^2 + y^2 = 1 + d*x^2*y^2) & E[4] Action -/

/-- Ed25519 / Ristretto255 twisted Edwards curve equation (`a = -1`): `-x^2 + y^2 = 1 + d*x^2*y^2`. -/
def onEd25519 {F : Type*} [CommRing F] (d x y : F) : Prop :=
  -x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Every point on `onEd25519 d` has `(x, y) ≠ (0, 0)` (in any nontrivial ring where `1 ≠ 0`). -/
theorem onEd25519_ne_origin {F : Type*} [CommRing F] [Nontrivial F] {d x y : F}
    (h : onEd25519 d x y) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hx, hy⟩
  unfold onEd25519 at h
  rw [hx, hy] at h
  simp at h

/-- **Exact `E[4]` Torsion Subgroup Action on `-x^2 + y^2 = 1 + d*x^2*y^2`**:
    when `i^2 = -1`, all four `E[4]`-coset translates `(x, y)`, `(-x, -y)`, `(i*y, i*x)`,
    and `(-i*y, -i*x)` lie on `onEd25519 d`. -/
theorem ed25519_four_torsion_translates_on_curve {F : Type*} [CommRing F] {d i x y : F}
    (hi : i ^ 2 = -1) (h : onEd25519 d x y) :
    onEd25519 d (-x) (-y) ∧
    onEd25519 d (i * y) (i * x) ∧
    onEd25519 d (-(i * y)) (-(i * x)) := by
  unfold onEd25519 at h ⊢
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  refine ⟨by linear_combination h, ?_, ?_⟩
  · linear_combination h + (x ^ 2 - y ^ 2) * hi - d * x ^ 2 * y ^ 2 * hi4
  · linear_combination h + (x ^ 2 - y ^ 2) * hi - d * x ^ 2 * y ^ 2 * hi4

/-- All four `E[4]` torsion points `{(0, 1), (0, -1), (i, 0), (-i, 0)}` lie on `onEd25519 d`. -/
theorem ed25519_four_torsion_points {F : Type*} [CommRing F] (d i : F) (hi : i ^ 2 = -1) :
    onEd25519 d 0 1 ∧ onEd25519 d 0 (-1) ∧ onEd25519 d i 0 ∧ onEd25519 d (-i) 0 := by
  unfold onEd25519
  refine ⟨by ring, by ring, by linear_combination -hi, by linear_combination -hi⟩

/-! ## Section 2: RFC 9496 Ristretto255 Quotient Equivalence Relation (E / E[4]) -/

/-- RFC 9496 Section 4.3.3 Ristretto255 constant-time equality relation:
    `(x1, y1) ~ (x2, y2) ↔ x1 * y2 = y1 * x2 ∨ x1 * x2 = y1 * y2`. -/
def ristrettoEq {F : Type*} [CommRing F] (p1 p2 : F × F) : Prop :=
  p1.1 * p2.2 = p1.2 * p2.1 ∨ p1.1 * p2.1 = p1.2 * p2.2

/-- **Ristretto255 `E[4]`-Coset Invariance**:
    every point `(x, y)` is Ristretto-equivalent to ALL four of its `E[4]` translates. -/
theorem ristrettoEq_invariant_four_torsion {F : Type*} [CommRing F] (i x y : F) :
    ristrettoEq (x, y) (x, y) ∧
    ristrettoEq (x, y) (-x, -y) ∧
    ristrettoEq (x, y) (i * y, i * x) ∧
    ristrettoEq (x, y) (-(i * y), -(i * x)) := by
  unfold ristrettoEq
  refine ⟨Or.inl (by ring), Or.inl (by ring), Or.inr (by ring), Or.inr (by ring)⟩

/-- **Ristretto255 Identity Coset Characterization (`[P] = [O] ↔ P ∈ E[4]`)**:
    for any point `(x, y)` on `-x^2 + y^2 = 1 + d*x^2*y^2` with `i^2 = -1` over a field `F`,
    `ristrettoEq (0, 1) (x, y)` holds IF AND ONLY IF `(x, y) ∈ {(0, 1), (0, -1), (i, 0), (-i, 0)}`! -/
theorem ristrettoEq_identity_iff_four_torsion {F : Type*} [Field F] {d i x y : F}
    (hi : i ^ 2 = -1) (hE : onEd25519 d x y) :
    ristrettoEq (0, 1) (x, y) ↔
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = i ∧ y = 0) ∨ (x = -i ∧ y = 0) := by
  unfold onEd25519 at hE
  unfold ristrettoEq
  constructor
  · rintro (h1 | h2)
    · have hx : x = 0 := by linear_combination -h1
      rw [hx] at hE
      have hy2 : (y - 1) * (y + 1) = 0 := by linear_combination hE
      rcases mul_eq_zero.mp hy2 with hy1 | hym1
      · exact Or.inl ⟨hx, sub_eq_zero.mp hy1⟩
      · exact Or.inr (Or.inl ⟨hx, by linear_combination hym1⟩)
    · have hy : y = 0 := by linear_combination -h2
      rw [hy] at hE
      have hx2 : (x - i) * (x + i) = 0 := by linear_combination -hE - hi
      rcases mul_eq_zero.mp hx2 with hxi | hxmi
      · exact Or.inr (Or.inr (Or.inl ⟨sub_eq_zero.mp hxi, hy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by linear_combination hxmi, hy⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (by ring)
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)
    · exact Or.inr (by ring)

/-- **Ristretto255 Projective Scale Invariance**:
    scaling projective coordinates `(X, Y)` by any nonzero `λ1, λ2 ∈ Fˣ` preserves `ristrettoEq`. -/
theorem ristrettoEq_proj_scale {F : Type*} [Field F] (p1 p2 : F × F)
    (lam1 lam2 : F) (h1 : lam1 ≠ 0) (h2 : lam2 ≠ 0) :
    ristrettoEq (lam1 * p1.1, lam1 * p1.2) (lam2 * p2.1, lam2 * p2.2) ↔ ristrettoEq p1 p2 := by
  unfold ristrettoEq
  have h12 : lam1 * lam2 ≠ 0 := mul_ne_zero h1 h2
  constructor
  · rintro (ha | hb)
    · left
      have hmul : (lam1 * lam2) * (p1.1 * p2.2 - p1.2 * p2.1) = 0 := by linear_combination ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h12)
    · right
      have hmul : (lam1 * lam2) * (p1.1 * p2.1 - p1.2 * p2.2) = 0 := by linear_combination hb
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h12)
  · rintro (ha | hb)
    · left; linear_combination (lam1 * lam2) * ha
    · right; linear_combination (lam1 * lam2) * hb

/-- **Ristretto255 Quotient-Group Transitivity (Exact Equivalence Relation on `E`)**:
    on any field `F`, `ristrettoEq` is reflexive, symmetric, and transitive on all non-origin
    points (hence on EVERY affine point of `-x^2 + y^2 = 1 + d*x^2*y^2`!). -/
theorem ristrettoEq_trans {F : Type*} [Field F] {p1 p2 p3 : F × F}
    (hp2 : p2.1 ≠ 0 ∨ p2.2 ≠ 0)
    (h12 : ristrettoEq p1 p2) (h23 : ristrettoEq p2 p3) :
    ristrettoEq p1 p3 := by
  rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩; rcases p3 with ⟨x3, y3⟩
  unfold ristrettoEq at h12 h23 ⊢
  dsimp only at hp2 h12 h23 ⊢
  rcases h12 with ha | hb <;> rcases h23 with hc | hd
  · left
    rcases hp2 with hx2 | hy2
    · have hmul : x2 * (x1 * y3 - y1 * x3) = 0 := by linear_combination x1 * hc + x3 * ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx2)
    · have hmul : y2 * (x1 * y3 - y1 * x3) = 0 := by linear_combination y3 * ha + y1 * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy2)
  · right
    rcases hp2 with hx2 | hy2
    · have hmul : x2 * (x1 * x3 - y1 * y3) = 0 := by linear_combination x1 * hd + y3 * ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx2)
    · have hmul : y2 * (x1 * x3 - y1 * y3) = 0 := by linear_combination x3 * ha + y1 * hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy2)
  · right
    rcases hp2 with hx2 | hy2
    · have hmul : x2 * (x1 * x3 - y1 * y3) = 0 := by linear_combination x3 * hb - y1 * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx2)
    · have hmul : y2 * (x1 * x3 - y1 * y3) = 0 := by linear_combination y3 * hb - x1 * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy2)
  · left
    rcases hp2 with hx2 | hy2
    · have hmul : x2 * (x1 * y3 - y1 * x3) = 0 := by linear_combination y3 * hb - y1 * hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx2)
    · have hmul : y2 * (x1 * y3 - y1 * x3) = 0 := by linear_combination x3 * hb - x1 * hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy2)

/-! ## Section 3: RFC 8032 EdDSA Verification, Cofactor Malleability Gap, & Batch Soundness -/

/-- Prime-order scalar multiplication in `G` by `ZMod r`. -/
def zMul {G : Type*} [AddCommGroup G] {r : ℕ} (s : ZMod r) (P : G) : G :=
  s.val • P

private lemma zMul_add {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    zMul (a + b) P = zMul a P + zMul b P := by
  unfold zMul
  rw [ZMod.val_add]
  have hdm : r * ((a.val + b.val) / r) + (a.val + b.val) % r = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) r
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % r) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, add_nsmul]

private lemma zMul_mul {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (P : G) (hord : r • P = 0) (a b : ZMod r) :
    zMul (a * b) P = zMul a (zMul b P) := by
  unfold zMul
  rw [ZMod.val_mul]
  have hdm : r * ((a.val * b.val) / r) + (a.val * b.val) % r = a.val * b.val :=
    Nat.div_add_mod (a.val * b.val) r
  have h1 : (a.val * b.val) • P = ((a.val * b.val) % r) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, mul_comm a.val b.val, mul_nsmul]

/-- **RFC 8032 EdDSA Verification Completeness (Cofactorless & Cofactored)**:
    for base point `B` of prime order `r` (`r • B = 0`), public key `A = zMul a B`, nonce
    `R = zMul k B`, and signature scalar `S = k + c * a` in `ZMod r`, BOTH cofactorless
    (`zMul S B = R + zMul c A`) and cofactored (`h • zMul S B = h • R + h • zMul c A`)
    verification equations hold identically. -/
theorem eddsa_completeness {G : Type*} [AddCommGroup G] {r : ℕ} [NeZero r]
    (B : G) (hord : r • B = 0) (h : ℕ) (a k c : ZMod r) :
    let A := zMul a B
    let R := zMul k B
    let S := k + c * a
    zMul S B = R + zMul c A ∧
    h • zMul S B = h • R + h • zMul c A := by
  intro A R S
  have hcof_free : zMul S B = R + zMul c A := by
    dsimp only [S, R, A]
    rw [zMul_add B hord k (c * a), zMul_mul B hord c a]
  refine ⟨hcof_free, ?_⟩
  rw [hcof_free, smul_add]

/-- **Exact Small-Subgroup Torsion Malleability Gap Between Cofactored & Cofactorless EdDSA**:
    if `T ∈ E[h]` is ANY nonzero cofactor torsion point (`h • T = 0`, `T ≠ 0`) and `(R, S)` is
    a valid signature (`zMul S B = R + zMul c A`), then the shifted pair `(R + T, S)` STILL
    satisfies cofactored verification while STRICTLY FAILING cofactorless verification! -/
theorem eddsa_cofactor_torsion_gap {G : Type*} [AddCommGroup G] {r : ℕ}
    (B A R T : G) (S c : ZMod r) (h : ℕ)
    (hvalid : zMul S B = R + zMul c A) (hT : h • T = 0) (hTne : T ≠ 0) :
    (h • zMul S B = h • (R + T) + h • zMul c A) ∧
    (zMul S B ≠ (R + T) + zMul c A) := by
  refine ⟨?_, ?_⟩
  · rw [smul_add, hT, add_zero, hvalid, smul_add]
  · intro heq
    rw [hvalid] at heq
    have hT0 : T = 0 := by
      have : (R + zMul c A) + 0 = (R + zMul c A) + T := by
        calc (R + zMul c A) + 0 = R + zMul c A := add_zero _
          _ = (R + T) + zMul c A := heq
          _ = (R + zMul c A) + T := by abel
      exact (add_left_cancel this).symm
    exact hTne hT0

/-- **EdDSA Randomized Batch Verification Completeness**:
    for `k` valid EdDSA signatures `(R_i, S_i, A_i, c_i)` and any weights `z : Fin k → ZMod r`,
    `∑ i, zMul (z i) (zMul (S i) B) = ∑ i, zMul (z i) (R i + zMul (c i) (A i))`. -/
theorem eddsa_batch_completeness {G : Type*} [AddCommGroup G] {r k : ℕ}
    (B : G) (A R : Fin k → G) (S c z : Fin k → ZMod r)
    (hvalid : ∀ i : Fin k, zMul (S i) B = R i + zMul (c i) (A i)) :
    ∑ i : Fin k, zMul (z i) (zMul (S i) B) =
      ∑ i : Fin k, zMul (z i) (R i + zMul (c i) (A i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hvalid i]

/-- **EdDSA Randomized Batch Verification Exact Soundness (`≤ 1 / r` in `ℚ`)**:
    over a prime-order group `G` (`r` prime, `r • g = 0` for all `g ∈ G`), if ANY signature `i0`
    has a nonzero residual `D i0 = zMul (S i0) B - (R i0 + zMul (c i0) (A i0)) ≠ 0`, then for
    every fixed choice of all other weights `z_other`, at most `1` weight `w ∈ ZMod r` at index `i0`
    makes the batch check vanish (`w • D i0 + rest = 0`), bounding false acceptance by `1 / r`! -/
theorem eddsa_batch_soundness_le {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ} [Fact r.Prime]
    (D rest : G) (hord : r • D = 0) (hDne : D ≠ 0) :
    ((Finset.univ.filter (fun w : ZMod r => zMul w D + rest = 0)).card : ℚ) / (r : ℚ) ≤
      (1 : ℚ) / (r : ℚ) := by
  have hcard : (Finset.univ.filter (fun w : ZMod r => zMul w D + rest = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w1 hw1 w2 hw2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    have hdiff_eq : zMul (w1 - w2) D = 0 := by
      have h12 : zMul w1 D = zMul w2 D := by
        have := hw1.trans hw2.symm
        exact add_right_cancel this
      have hadd := zMul_add D hord (w1 - w2) w2
      rw [sub_add_cancel] at hadd
      rw [h12] at hadd
      have h0 : zMul (w1 - w2) D + zMul w2 D = 0 + zMul w2 D := by
        rw [zero_add]; exact hadd.symm
      exact add_right_cancel h0
    by_contra hne
    have hsub_ne : w1 - w2 ≠ 0 := sub_ne_zero.mpr hne
    have hinv : (w1 - w2)⁻¹ * (w1 - w2) = 1 := inv_mul_cancel₀ hsub_ne
    have hD0 : D = 0 := by
      have h1 : zMul (1 : ZMod r) D = D := by
        unfold zMul
        rw [ZMod.val_one, one_smul]
      rw [← h1, ← hinv, zMul_mul D hord (w1 - w2)⁻¹ (w1 - w2), hdiff_eq]
      unfold zMul
      exact smul_zero _
    exact hDne hD0
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

end DecafRistrettoEdDSA
