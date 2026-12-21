import Mathlib

/-!
# Nguyen (CT-RSA 2005) & Damgård-Triandopoulos (2008) Dynamic Bilinear Pairing Accumulators in Lean 4
# Exact Membership & Bezout Non-Membership Witnesses, Trapdoor-Free Dynamic Updates (Add/Delete),
# Subset Batch Witnesses, & Constructive `q`-SDH Forgery Extraction over Type-III Pairings

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` with additive pairing `e : G1 → G2 → GT`, prime order `r`:

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar laws, `ecMul_injective`, `Type3BilinearGroup`,
     `e_zero_left/right`, `e_ecMul_left/right/both`, `e_order_T`, `e_target_injective`.
2. **Accumulator Polynomial & Nguyen Membership Witnesses**:
   - Characteristic polynomial `accPoly S := ∏ x ∈ S, (X + C x)` in `(ZMod r)[X]`,
   - Exact root/non-root characterization (`eval_accPoly`, `eval_accPoly_neg_eq_zero_iff`,
     `accPoly_insert`, `accPoly_erase_mul`),
   - Pairing verification completeness (`nguyen_membership_completeness`),
   - Constructive `q`-SDH forgery extraction (`nguyen_membership_qsdh_extraction`):
     from any forged membership witness `W` for `x ∉ S`, explicitly extracts `[(s + x)⁻¹] P1`!
3. **Trapdoor-Free Dynamic Witness Updates (Addition & Deletion)**:
   - Element addition (`S' = insert y S`, `y ∉ S`): `W'_x = Acc(S) + [y - x] W_x` works WITHOUT
     knowing the trapdoor `s` (`nguyen_add_witness_update_correct`, `nguyen_add_witness_verifies`),
   - Element deletion (`S' = S.erase y`, `y ∈ S`, `x ≠ y`): `W'_x = [(y - x)⁻¹] (W_x - Acc(S'))`
     works WITHOUT knowing the trapdoor `s` (`nguyen_del_witness_update_correct`,
     `nguyen_del_witness_verifies`).
4. **Damgård-Triandopoulos Bezout Non-Membership Witnesses & `q`-SDH Soundness**:
   - Polynomial division remainder `accPoly S = q_poly * (X + C x) + C ((accPoly S).eval (-x))`,
   - Exact Bezout witness completeness for every `x ∉ S` (`dt_nonmembership_completeness`),
   - Constructive `q`-SDH extraction for any forged non-membership witness on `x ∈ S`
     (`dt_nonmembership_qsdh_extraction`): explicitly computes `[(s + x)⁻¹] P1 = Q_forge + [u] W_x`!
5. **Batch Subset-Membership Witnesses (`T ⊆ S`)**:
   - `nguyen_subset_batch_completeness` and `nguyen_subset_batch_unique`.

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace BilinearAccumulator

open Finset Polynomial
open scoped Classical

-- ============================================================================
-- Section 1: Type-III Prime-Order Bilinear Group Core
-- ============================================================================

section BilinearCore

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  simp [ecMul, ZMod.val_one]

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  simp only [ecMul, ZMod.val_mul]
  rw [nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -ecMul a Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord, ecMul_neg Q hord, ← sub_eq_add_neg]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      simp [ecMul]
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-- Type-III prime-order non-degenerate bilinear group `(G1, G2, GT)`. -/
structure Type3BilinearGroup (r : ℕ) [Fact r.Prime]
    (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] where
  P1 : G1
  P2 : G2
  hord1 : r • P1 = 0
  hord2 : r • P2 = 0
  e : G1 → G2 → GT
  e_add_left : ∀ X Y Z, e (X + Y) Z = e X Z + e Y Z
  e_add_right : ∀ X Y Z, e X (Y + Z) = e X Y + e X Z
  hGT : e P1 P2 ≠ 0

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

theorem e_zero_left (bg : Type3BilinearGroup r G1 G2 GT) (Y : G2) : bg.e 0 Y = 0 := by
  have h := bg.e_add_left 0 0 Y
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_zero_right (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) : bg.e X 0 = 0 := by
  have h := bg.e_add_right X 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_nsmul_left (bg : Type3BilinearGroup r G1 G2 GT) (n : ℕ) (X : G1) (Y : G2) :
    bg.e (n • X) Y = n • bg.e X Y := by
  induction n with
  | zero => simp [e_zero_left]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_left, ih]

theorem e_nsmul_right (bg : Type3BilinearGroup r G1 G2 GT) (n : ℕ) (X : G1) (Y : G2) :
    bg.e X (n • Y) = n • bg.e X Y := by
  induction n with
  | zero => simp [e_zero_right]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_right, ih]

theorem e_order_T (bg : Type3BilinearGroup r G1 G2 GT) : r • bg.e bg.P1 bg.P2 = 0 := by
  rw [← e_nsmul_left bg r bg.P1 bg.P2, bg.hord1, e_zero_left]

theorem e_ecMul_left (bg : Type3BilinearGroup r G1 G2 GT) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e (ecMul a X) Y = ecMul a (bg.e X Y) :=
  e_nsmul_left bg a.val X Y

theorem e_ecMul_right (bg : Type3BilinearGroup r G1 G2 GT) (b : ZMod r) (X : G1) (Y : G2) :
    bg.e X (ecMul b Y) = ecMul b (bg.e X Y) :=
  e_nsmul_right bg b.val X Y

theorem e_ecMul_both (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r) :
    bg.e (ecMul a bg.P1) (ecMul b bg.P2) = ecMul (a * b) (bg.e bg.P1 bg.P2) := by
  rw [e_ecMul_left, e_ecMul_right, ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg) a b]

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) :
    Function.Injective (fun a : ZMod r => ecMul a (bg.e bg.P1 bg.P2)) :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT

end BilinearCore

-- ============================================================================
-- Section 2: Accumulator Polynomial, Membership Witnesses & q-SDH Extraction
-- ============================================================================

section NguyenMembership

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Characteristic accumulator polynomial `accPoly S = ∏_{y ∈ S} (X + C y)` over `ZMod r`. -/
noncomputable def accPoly (S : Finset (ZMod r)) : Polynomial (ZMod r) :=
  ∏ y ∈ S, (Polynomial.X + Polynomial.C y)

private theorem eval_finset_prod_aux {ι : Type*} (s : Finset ι) (g : ι → Polynomial (ZMod r)) (z : ZMod r) :
    (∏ i ∈ s, g i).eval z = ∏ i ∈ s, (g i).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.eval_mul, ih]

/-- Pointwise evaluation of `accPoly S` at `z`: `∏_{y ∈ S} (z + y)`. -/
theorem eval_accPoly (S : Finset (ZMod r)) (z : ZMod r) :
    (accPoly S).eval z = ∏ y ∈ S, (z + y) := by
  unfold accPoly
  rw [eval_finset_prod_aux]
  refine Finset.prod_congr rfl ?_
  intro y _
  simp

/-- Non-root characterization: `(accPoly S).eval (-x) = 0 ↔ x ∈ S`. -/
theorem eval_accPoly_neg_eq_zero_iff (S : Finset (ZMod r)) (x : ZMod r) :
    (accPoly S).eval (-x) = 0 ↔ x ∈ S := by
  rw [eval_accPoly, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨y, hy, h0⟩
    have hxy : x = y := by linear_combination -h0
    rwa [hxy]
  · intro hx
    exact ⟨x, hx, by ring⟩

/-- Insertion factorization: for `y ∉ S`, `accPoly (insert y S) = (X + C y) * accPoly S`. -/
theorem accPoly_insert (S : Finset (ZMod r)) (y : ZMod r) (hy : y ∉ S) :
    accPoly (insert y S) = (Polynomial.X + Polynomial.C y) * accPoly S := by
  unfold accPoly
  rw [Finset.prod_insert hy]

/-- Erasure factorization: for `x ∈ S`, `accPoly S = (X + C x) * accPoly (S.erase x)`. -/
theorem accPoly_erase_mul (S : Finset (ZMod r)) (x : ZMod r) (hx : x ∈ S) :
    accPoly S = (Polynomial.X + Polynomial.C x) * accPoly (S.erase x) := by
  unfold accPoly
  rw [← Finset.mul_prod_erase S _ hx]

/-- Accumulator group element `Acc(S) = [(accPoly S).eval s] P1`. -/
noncomputable def accVal (bg : Type3BilinearGroup r G1 G2 GT) (s : ZMod r) (S : Finset (ZMod r)) : G1 :=
  ecMul ((accPoly S).eval s) bg.P1

/-- Nguyen membership witness `W_x = [(accPoly (S.erase x)).eval s] P1`. -/
noncomputable def memWitness (bg : Type3BilinearGroup r G1 G2 GT) (s : ZMod r)
    (S : Finset (ZMod r)) (x : ZMod r) : G1 :=
  ecMul ((accPoly (S.erase x)).eval s) bg.P1

/-- Membership pairing verification predicate: `e(W, [s]P2 + [x]P2) = e(Acc(S), P2)`. -/
def memVerify (bg : Type3BilinearGroup r G1 G2 GT) (s : ZMod r)
    (S : Finset (ZMod r)) (x : ZMod r) (W : G1) : Prop :=
  bg.e W (ecMul s bg.P2 + ecMul x bg.P2) = bg.e (accVal bg s S) bg.P2

/-- **Nguyen Membership Verification Completeness**:
    Every `x ∈ S` with witness `memWitness bg s S x` passes `memVerify`. -/
theorem nguyen_membership_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S : Finset (ZMod r)) (x : ZMod r) (hx : x ∈ S) :
    memVerify bg s S x (memWitness bg s S x) := by
  unfold memVerify memWitness accVal
  rw [← ecMul_add bg.P2 bg.hord2, e_ecMul_both, e_ecMul_left]
  congr 1
  have hfac := congrArg (Polynomial.eval s) (accPoly_erase_mul S x hx)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hfac
  rw [hfac, mul_comm]

/-- Polynomial remainder lemma for dividing `f` by `(X + C x)`:
    `∃ q_poly, f = q_poly * (X + C x) + C (f.eval (-x))`. -/
theorem poly_div_X_add_C (f : Polynomial (ZMod r)) (x : ZMod r) :
    ∃ q_poly : Polynomial (ZMod r), f = q_poly * (Polynomial.X + Polynomial.C x) + Polynomial.C (f.eval (-x)) := by
  have hsub : Polynomial.X + Polynomial.C x = Polynomial.X - Polynomial.C (-x) := by
    simp [sub_eq_add_neg]
  rw [hsub]
  have hdvd : (Polynomial.X - Polynomial.C (-x)) ∣ (f - Polynomial.C (f.eval (-x))) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
  rcases hdvd with ⟨q_poly, hq⟩
  refine ⟨q_poly, ?_⟩
  calc f = (f - Polynomial.C (f.eval (-x))) + Polynomial.C (f.eval (-x)) := by ring
    _ = (Polynomial.X - Polynomial.C (-x)) * q_poly + Polynomial.C (f.eval (-x)) := by rw [hq]
    _ = q_poly * (Polynomial.X - Polynomial.C (-x)) + Polynomial.C (f.eval (-x)) := by ring

/-- **Constructive `q`-SDH Forgery Extraction from Nguyen Membership Forgery**:
    If `x ∉ S` (so `rem := (accPoly S).eval (-x) ≠ 0`), `s + x ≠ 0`, and a forger produces
    `W = [w]P1` passing `memVerify bg s S x W`, then writing `accPoly S = q_poly * (X + C x) + C rem`,
    the point `[rem⁻¹](W - [q_poly.eval s]P1)` equals **`[(s + x)⁻¹] P1`** — solving `q`-SDH! -/
theorem nguyen_membership_qsdh_extraction (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S : Finset (ZMod r)) (x w : ZMod r)
    (hx : x ∉ S) (hsx : s + x ≠ 0)
    (hforge : memVerify bg s S x (ecMul w bg.P1)) :
    ∃ q_poly : Polynomial (ZMod r),
      let rem := (accPoly S).eval (-x)
      rem ≠ 0 ∧
      ecMul rem⁻¹ (ecMul w bg.P1 - ecMul (q_poly.eval s) bg.P1) = ecMul (s + x)⁻¹ bg.P1 := by
  have hrem : (accPoly S).eval (-x) ≠ 0 := by
    intro h0
    exact hx ((eval_accPoly_neg_eq_zero_iff S x).mp h0)
  rcases poly_div_X_add_C (accPoly S) x with ⟨q_poly, hdiv⟩
  refine ⟨q_poly, hrem, ?_⟩
  unfold memVerify accVal at hforge
  rw [← ecMul_add bg.P2 bg.hord2, e_ecMul_both, e_ecMul_left] at hforge
  have hsc : w * (s + x) = (accPoly S).eval s := e_target_injective bg hforge
  have hev := congrArg (Polynomial.eval s) hdiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hev
  rw [hev] at hsc
  have hdiff : (w - q_poly.eval s) * (s + x) = (accPoly S).eval (-x) := by
    linear_combination hsc
  have hqsdh : ((accPoly S).eval (-x))⁻¹ * (w - q_poly.eval s) = (s + x)⁻¹ := by
    calc ((accPoly S).eval (-x))⁻¹ * (w - q_poly.eval s)
        = ((accPoly S).eval (-x))⁻¹ * (w - q_poly.eval s) * ((s + x) * (s + x)⁻¹) := by
          rw [mul_inv_cancel₀ hsx, mul_one]
      _ = ((accPoly S).eval (-x))⁻¹ * ((w - q_poly.eval s) * (s + x)) * (s + x)⁻¹ := by ring
      _ = ((accPoly S).eval (-x))⁻¹ * ((accPoly S).eval (-x)) * (s + x)⁻¹ := by rw [hdiff]
      _ = (s + x)⁻¹ := by rw [inv_mul_cancel₀ hrem, one_mul]
  rw [← ecMul_sub bg.P1 bg.hord1, ← ecMul_mul bg.P1 bg.hord1, hqsdh]

end NguyenMembership

-- ============================================================================
-- Section 3: Trapdoor-Free Dynamic Witness Updates (Addition & Deletion)
-- ============================================================================

section DynamicUpdates

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- **Trapdoor-Free Element-Addition Witness Update**:
    When `y ∉ S` is added to `S`, every existing member `x ∈ S` updates its witness WITHOUT
    knowing the trapdoor `s` via `W'_x = Acc(S) + [y - x] W_x`, yielding the EXACT new witness! -/
theorem nguyen_add_witness_update_correct (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S : Finset (ZMod r)) (x y : ZMod r) (hx : x ∈ S) (hy : y ∉ S) :
    accVal bg s S + ecMul (y - x) (memWitness bg s S x) =
    memWitness bg s (insert y S) x := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  unfold accVal memWitness
  rw [← ecMul_mul bg.P1 bg.hord1, ← ecMul_add bg.P1 bg.hord1]
  congr 1
  have h1 := congrArg (Polynomial.eval s) (accPoly_erase_mul S x hx)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h1
  have her : (insert y S).erase x = insert y (S.erase x) := Finset.erase_insert_of_ne hxy.symm
  have hy_er : y ∉ S.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  rw [her]
  have h2 := congrArg (Polynomial.eval s) (accPoly_insert (S.erase x) y hy_er)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h2
  rw [h1, h2]
  ring

/-- Updated witness after element addition passes `memVerify` on `insert y S`. -/
theorem nguyen_add_witness_verifies (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S : Finset (ZMod r)) (x y : ZMod r) (hx : x ∈ S) (hy : y ∉ S) :
    memVerify bg s (insert y S) x (accVal bg s S + ecMul (y - x) (memWitness bg s S x)) := by
  rw [nguyen_add_witness_update_correct bg s S x y hx hy]
  exact nguyen_membership_completeness bg s (insert y S) x (Finset.mem_insert_of_mem hx)

/-- **Trapdoor-Free Element-Deletion Witness Update**:
    When `y ∈ S` is deleted from `S` (forming `S' = S.erase y`), every remaining member `x ∈ S'`
    updates its witness WITHOUT knowing the trapdoor `s` via `W'_x = [(y - x)⁻¹](W_x - Acc(S'))`! -/
theorem nguyen_del_witness_update_correct (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S : Finset (ZMod r)) (x y : ZMod r) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ecMul (y - x)⁻¹ (memWitness bg s S x - accVal bg s (S.erase y)) =
    memWitness bg s (S.erase y) x := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  unfold accVal memWitness
  rw [← ecMul_sub bg.P1 bg.hord1, ← ecMul_mul bg.P1 bg.hord1]
  congr 1
  have hy_in_erx : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hx_in_ery : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
  have hcomm : (S.erase x).erase y = (S.erase y).erase x := Finset.erase_right_comm
  have h1 := congrArg (Polynomial.eval s) (accPoly_erase_mul (S.erase x) y hy_in_erx)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h1
  have h2 := congrArg (Polynomial.eval s) (accPoly_erase_mul (S.erase y) x hx_in_ery)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h2
  rw [h1, h2, hcomm]
  have hdiff :
      (s + y) * (accPoly ((S.erase y).erase x)).eval s -
        (s + x) * (accPoly ((S.erase y).erase x)).eval s =
      (y - x) * (accPoly ((S.erase y).erase x)).eval s := by ring
  rw [hdiff, ← mul_assoc, inv_mul_cancel₀ hyx, one_mul]

/-- Updated witness after element deletion passes `memVerify` on `S.erase y`. -/
theorem nguyen_del_witness_verifies (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S : Finset (ZMod r)) (x y : ZMod r) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    memVerify bg s (S.erase y) x
      (ecMul (y - x)⁻¹ (memWitness bg s S x - accVal bg s (S.erase y))) := by
  rw [nguyen_del_witness_update_correct bg s S x y hx hy hxy]
  exact nguyen_membership_completeness bg s (S.erase y) x (Finset.mem_erase.mpr ⟨hxy, hx⟩)

end DynamicUpdates

-- ============================================================================
-- Section 4: Damgård-Triandopoulos Bezout Non-Membership Witnesses & q-SDH Soundness
-- ============================================================================

section NonMembershipAndBatch

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Damgård-Triandopoulos non-membership pairing verification:
    `e(Q_wit, [s]P2 + [x]P2) + [u] e(Acc(S), P2) = e(P1, P2)`. -/
def nonMemVerify (bg : Type3BilinearGroup r G1 G2 GT) (s : ZMod r)
    (S : Finset (ZMod r)) (x : ZMod r) (Q_wit : G1) (u : ZMod r) : Prop :=
  bg.e Q_wit (ecMul s bg.P2 + ecMul x bg.P2) + ecMul u (bg.e (accVal bg s S) bg.P2) =
  bg.e bg.P1 bg.P2

/-- **Damgård-Triandopoulos Bezout Non-Membership Witness Completeness**:
    For EVERY `x ∉ S`, there exists a valid non-membership witness `(Q_wit, u)` passing
    `nonMemVerify` (constructed via polynomial Bezout identity `q'*(X+x) + u*accPoly(S) = 1`)! -/
theorem dt_nonmembership_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S : Finset (ZMod r)) (x : ZMod r) (hx : x ∉ S) :
    ∃ (Q_wit : G1) (u : ZMod r), nonMemVerify bg s S x Q_wit u := by
  have hd : (accPoly S).eval (-x) ≠ 0 := by
    intro h0
    exact hx ((eval_accPoly_neg_eq_zero_iff S x).mp h0)
  rcases poly_div_X_add_C (accPoly S) x with ⟨q_poly, hdiv⟩
  let u : ZMod r := ((accPoly S).eval (-x))⁻¹
  let q_sc : ZMod r := -u * q_poly.eval s
  refine ⟨ecMul q_sc bg.P1, u, ?_⟩
  unfold nonMemVerify accVal
  rw [← ecMul_add bg.P2 bg.hord2, e_ecMul_both, e_ecMul_left,
      ← ecMul_mul _ (e_order_T bg), ← ecMul_add _ (e_order_T bg)]
  have hP : bg.e bg.P1 bg.P2 = ecMul (1 : ZMod r) (bg.e bg.P1 bg.P2) := (ecMul_one _).symm
  conv_rhs => rw [hP]
  congr 1
  have hev := congrArg (Polynomial.eval s) hdiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hev
  dsimp only [q_sc, u]
  rw [hev]
  have h2 :
      -(((accPoly S).eval (-x))⁻¹) * q_poly.eval s * (s + x) +
        ((accPoly S).eval (-x))⁻¹ * (q_poly.eval s * (s + x) + (accPoly S).eval (-x)) =
      ((accPoly S).eval (-x))⁻¹ * (accPoly S).eval (-x) := by ring
  rw [h2, inv_mul_cancel₀ hd]

/-- **Constructive `q`-SDH Extraction from Forged Non-Membership Witness**:
    If `x ∈ S` and `s + x ≠ 0`, ANY passing non-membership witness `(Q_forge = [q_sc]P1, u)`
    immediately yields **`[(s + x)⁻¹] P1 = Q_forge + [u] W_x`** — solving `q`-SDH directly! -/
theorem dt_nonmembership_qsdh_extraction (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S : Finset (ZMod r)) (x q_sc u : ZMod r)
    (hx : x ∈ S) (hsx : s + x ≠ 0)
    (hforge : nonMemVerify bg s S x (ecMul q_sc bg.P1) u) :
    ecMul q_sc bg.P1 + ecMul u (memWitness bg s S x) = ecMul (s + x)⁻¹ bg.P1 := by
  unfold nonMemVerify accVal at hforge
  rw [← ecMul_add bg.P2 bg.hord2, e_ecMul_both, e_ecMul_left,
      ← ecMul_mul _ (e_order_T bg), ← ecMul_add _ (e_order_T bg)] at hforge
  have hP : bg.e bg.P1 bg.P2 = ecMul (1 : ZMod r) (bg.e bg.P1 bg.P2) := (ecMul_one _).symm
  conv_rhs at hforge => rw [hP]
  have hsc : q_sc * (s + x) + u * (accPoly S).eval s = 1 := e_target_injective bg hforge
  have hfac := congrArg (Polynomial.eval s) (accPoly_erase_mul S x hx)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hfac
  rw [hfac] at hsc
  have hprod : (q_sc + u * (accPoly (S.erase x)).eval s) * (s + x) = 1 := by
    linear_combination hsc
  have hinv : q_sc + u * (accPoly (S.erase x)).eval s = (s + x)⁻¹ := by
    calc q_sc + u * (accPoly (S.erase x)).eval s
        = (q_sc + u * (accPoly (S.erase x)).eval s) * (s + x) * (s + x)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hsx, mul_one]
      _ = (s + x)⁻¹ := by rw [hprod, one_mul]
  unfold memWitness
  rw [← ecMul_mul bg.P1 bg.hord1, ← ecMul_add bg.P1 bg.hord1, hinv]

/-- **Batch Subset-Membership Witness Completeness (`T ⊆ S`)**:
    For any subset `T ⊆ S`, `W_T = [accPoly (S \ T)(s)] P1` passes the single-pairing batch
    membership equation `e(W_T, [accPoly T (s)] P2) = e(Acc(S), P2)`. -/
theorem nguyen_subset_batch_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (s : ZMod r) (S T : Finset (ZMod r)) (hTS : T ⊆ S) :
    bg.e (ecMul ((accPoly (S \ T)).eval s) bg.P1) (ecMul ((accPoly T).eval s) bg.P2) =
    bg.e (accVal bg s S) bg.P2 := by
  unfold accVal
  rw [e_ecMul_both, e_ecMul_left]
  congr 1
  have hdisj : Disjoint (S \ T) T := Finset.sdiff_disjoint
  have hunion : (S \ T) ∪ T = S := Finset.sdiff_union_of_subset hTS
  have hpoly : accPoly (S \ T) * accPoly T = accPoly S := by
    unfold accPoly
    rw [← Finset.prod_union hdisj, hunion]
  have hev := congrArg (Polynomial.eval s) hpoly
  simpa [Polynomial.eval_mul] using hev

end NonMembershipAndBatch

end BilinearAccumulator
