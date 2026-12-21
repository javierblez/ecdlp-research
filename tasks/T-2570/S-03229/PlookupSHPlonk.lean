import Mathlib

/-!
# Plookup (Gabizon & Williamson 2020) & SHPlonk (Boneh-Drake-Fisch-Gabizon 2020)
# Multi-Point KZG Openings in Lean 4
# Randomized Difference Grand-Product Lookup Soundness & Single-Pairing Multi-Subset KZG

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` and `Polynomial (ZMod r)` (`[Fact r.Prime]`):

1. **Type-III Prime-Order Bilinear Group & KZG Core**:
   - `ecMul` scalar laws, `ecMul_injective`, `Type3BilinearGroup`,
     `e_zero_left/right`, `e_neg_left`, `e_sub_left`, `e_ecMul_left/right/both`,
     `e_sum_left`, `e_order_T`, `e_target_injective`.
2. **Plookup (Gabizon & Williamson 2020) Grand-Product Lookup Argument**:
   - Repeated-element collapse identity (`plookup_repeat_factor`):
     `γ * (1 + β) + a + β * a = (1 + β) * (γ + a)`.
   - Bijection-certified Plookup grand-product completeness (`plookup_grand_product_completeness`):
     whenever the sorted merged adjacent pairs `(s_k, s_{k+1})` are a permutation of the
     witness repeated pairs `{(f_i, f_i)}` together with the table adjacent pairs `{(t_j, t_{j+1})}`,
     `(1 + β)^n * (∏ (γ + f_i)) * (∏ (γ*(1+β) + t_j + β*t_{j+1})) = ∏ (γ*(1+β) + s_k + β*s_{k+1})`
     holds IDENTICALLY for all `(β, γ)`.
   - Exact polynomial-in-`γ` Plookup soundness (`plookup_poly_soundness_le_deg_div_r`):
     if the univariate difference polynomial `F(β, X) - G(β, X) ≠ 0` of degree `≤ D`, then at most
     `D` random challenges `γ ∈ ZMod r` produce a false grand-product match (`≤ D / r` in `ℚ`).
   - Univariate multiset equality theorem (`plookup_monic_prod_roots_eq`): two monic linear
     factor products `∏_{a ∈ M1} (X + C a) = ∏_{a ∈ M2} (X + C a)` force identical multisets
     `M1 = M2`!
3. **SHPlonk (BDFG20) Multi-Polynomial Multi-Point KZG Opening Protocol**:
   - Multi-subset vanishing polynomials `Z_T = Z_{S_i} * Z_{T \ S_i}` over `Fin k`,
     round-1 aggregation quotient `W = ∑ γ^i * Z_{T \ S_i} * q_i`, and round-2 linearized
     polynomial `L(X) = (∑ γ^i * Z_{T \ S_i}(z) * (f_i(X) - r_i(z))) - Z_T(z) * W(X)`.
   - Exact Round-1 divisibility (`shplonk_quotient_exact`):
     `Z_T * W = ∑ γ^i * Z_{T \ S_i} * (f_i - r_i)`.
   - Exact Round-2 vanishing at `z` (`shplonk_linearized_eval_zero`): `L(z) = 0`, so
     `(X - C z) ∣ L(X)` (`shplonk_linearized_div_X_sub_z`).
   - **Single-Pairing SHPlonk Verification Completeness** (`shplonk_single_pairing_completeness`):
     verifies ALL `k` polynomials on ALL distinct subsets `S_1, ..., S_k` via ONE pairing check
     `e(F_lin - [Z_T(z)]W_com + [z]W'_com, P2) = e(W'_com, [τ]P2)`!
   - **SHPlonk Non-Degeneracy Evaluation Soundness** (`shplonk_verify_iff_eval`):
     the single pairing check holds iff `L(τ) = (τ - z) * w'`.
   - **Two-Polynomial SHPlonk Soundness (`≤ 1 / r` in `ℚ`)** (`shplonk_two_poly_batch_soundness_le_inv_r`):
     if either polynomial opening `(f_0, r_0)` or `(f_1, r_1)` fails at `z` (`Z_{T\S_i}(z) ≠ 0`),
     at most ONE round-1 aggregation challenge `γ ∈ ZMod r` yields a false vanishing linear combination!

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace PlookupSHPlonk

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

theorem ecMul_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod r) (Q : G) (hord : r • Q = 0) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.cons_induction with
  | empty => simp [ecMul_zero]
  | cons a t _ha ih => rw [Finset.sum_cons, Finset.sum_cons, ecMul_add Q hord, ih]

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

theorem e_neg_left (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) (Y : G2) :
    bg.e (-X) Y = -bg.e X Y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bg.e_add_left, neg_add_cancel, e_zero_left]

theorem e_sub_left (bg : Type3BilinearGroup r G1 G2 GT) (X1 X2 : G1) (Y : G2) :
    bg.e (X1 - X2) Y = bg.e X1 Y - bg.e X2 Y := by
  rw [sub_eq_add_neg, bg.e_add_left, e_neg_left, ← sub_eq_add_neg]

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

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r)
    (h : ecMul a (bg.e bg.P1 bg.P2) = ecMul b (bg.e bg.P1 bg.P2)) : a = b :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT h

end BilinearCore

-- ============================================================================
-- Section 2: Plookup (Gabizon & Williamson 2020) Grand-Product Lookup Argument
-- ============================================================================

section PlookupArgument

variable {r : ℕ} [Fact r.Prime]

/-- Plookup randomized pair term `γ * (1 + β) + a + β * b`. -/
def plookupTerm (β γ a b : ZMod r) : ZMod r :=
  γ * (1 + β) + a + β * b

/-- **Plookup Repeated-Element Collapse Identity**:
    For an adjacent equal pair `(a, a)`, `γ*(1+β) + a + β*a = (1+β)*(γ + a)`. -/
theorem plookup_repeat_factor (β γ a : ZMod r) :
    plookupTerm β γ a a = (1 + β) * (γ + a) := by
  dsimp only [plookupTerm]
  ring

/-- Plookup numerator grand product:
    `F(β, γ) = (1 + β)^n * (∏_{i : Fin n} (γ + f_i)) * (∏_{j : Fin m} plookupTerm β γ (tL j) (tR j))`. -/
def plookupLHS {n m : ℕ} (f : Fin n → ZMod r) (tL tR : Fin m → ZMod r) (β γ : ZMod r) : ZMod r :=
  (1 + β) ^ n * (∏ i : Fin n, (γ + f i)) * (∏ j : Fin m, plookupTerm β γ (tL j) (tR j))

/-- Plookup denominator grand product over merged sorted adjacent pairs `(sL k, sR k)`:
    `G(β, γ) = ∏_{k : Fin (n + m)} plookupTerm β γ (sL k) (sR k)`. -/
def plookupRHS {n m : ℕ} (sL sR : Fin (n + m) → ZMod r) (β γ : ZMod r) : ZMod r :=
  ∏ k : Fin (n + m), plookupTerm β γ (sL k) (sR k)

/-- **Plookup Grand-Product Completeness**:
    Whenever there is a bijection `π : Fin n ⊕ Fin m ≃ Fin (n + m)` matching each witness
    element `f_i` to a repeated adjacent pair `(sL (π (inl i)), sR (π (inl i))) = (f_i, f_i)`
    and each table transition `(tL j, tR j)` to `(sL (π (inr j)), sR (π (inr j)))`,
    `plookupLHS f tL tR β γ = plookupRHS sL sR β γ` for EVERY `(β, γ) : ZMod r × ZMod r`! -/
theorem plookup_grand_product_completeness {n m : ℕ}
    (f : Fin n → ZMod r) (tL tR : Fin m → ZMod r) (sL sR : Fin (n + m) → ZMod r)
    (π : Fin n ⊕ Fin m ≃ Fin (n + m))
    (hf : ∀ i : Fin n, sL (π (Sum.inl i)) = f i ∧ sR (π (Sum.inl i)) = f i)
    (ht : ∀ j : Fin m, sL (π (Sum.inr j)) = tL j ∧ sR (π (Sum.inr j)) = tR j)
    (β γ : ZMod r) :
    plookupLHS f tL tR β γ = plookupRHS sL sR β γ := by
  dsimp only [plookupLHS, plookupRHS]
  have hperm :
      (∏ k : Fin (n + m), plookupTerm β γ (sL k) (sR k)) =
      (∏ x : Fin n ⊕ Fin m, plookupTerm β γ (sL (π x)) (sR (π x))) :=
    (Equiv.prod_comp π (fun k => plookupTerm β γ (sL k) (sR k))).symm
  rw [hperm, Fintype.prod_sum_type]
  have h1 :
      (∏ i : Fin n, plookupTerm β γ (sL (π (Sum.inl i))) (sR (π (Sum.inl i)))) =
      (1 + β) ^ n * (∏ i : Fin n, (γ + f i)) := by
    have hrew :
        (∏ i : Fin n, plookupTerm β γ (sL (π (Sum.inl i))) (sR (π (Sum.inl i)))) =
        (∏ i : Fin n, (1 + β) * (γ + f i)) := by
      apply Finset.prod_congr rfl; intro i _
      rw [(hf i).1, (hf i).2, plookup_repeat_factor]
    rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 :
      (∏ j : Fin m, plookupTerm β γ (sL (π (Sum.inr j))) (sR (π (Sum.inr j)))) =
      (∏ j : Fin m, plookupTerm β γ (tL j) (tR j)) := by
    apply Finset.prod_congr rfl; intro j _
    rw [(ht j).1, (ht j).2]
  rw [h1, h2]

/-- **Plookup Univariate Polynomial-in-`γ` Soundness (`≤ D / r` in `ℚ`)**:
    For any nonzero polynomial `P : Polynomial (ZMod r)` of degree `≤ D` (in particular
    `P(X) = F_poly(β, X) - G_poly(β, X)` when the lookup multiset differs), at most `D`
    challenges `γ ∈ ZMod r` satisfy `P.eval γ = 0`, giving false-accept probability `≤ D / r`. -/
theorem plookup_poly_soundness_le_deg_div_r (P : Polynomial (ZMod r)) (D : ℕ)
    (hne : P ≠ 0) (hdeg : P.natDegree ≤ D) :
    ((Finset.univ.filter (fun γ : ZMod r => P.eval γ = 0)).card : ℚ) / (r : ℚ) ≤
      (D : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (Fact.out : r.Prime).pos
  apply div_le_div_of_nonneg_right _ (le_of_lt hr_pos)
  have hsub : Finset.univ.filter (fun γ : ZMod r => P.eval γ = 0) ⊆ P.roots.toFinset := by
    intro γ hγ
    rw [Finset.mem_filter] at hγ
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    exact hγ.2
  have hcard : (Finset.univ.filter (fun γ : ZMod r => P.eval γ = 0)).card ≤ D :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le P.roots)
        (le_trans (Polynomial.card_roots' P) hdeg))
  exact_mod_cast hcard

/-- **Unique Multiset Recovery from Monic Linear-Factor Products**:
    If `∏_{a ∈ M1} (X - C a) = ∏_{a ∈ M2} (X - C a)` in `Polynomial (ZMod r)`,
    then the multisets `M1` and `M2` are IDENTICAL! -/
theorem plookup_monic_prod_roots_eq (M1 M2 : Multiset (ZMod r))
    (heq : (M1.map (fun a => X - C a)).prod = (M2.map (fun a => X - C a)).prod) :
    M1 = M2 := by
  have h1 : ((M1.map (fun a => X - C a)).prod).roots = M1 := Polynomial.roots_multiset_prod_X_sub_C M1
  have h2 : ((M2.map (fun a => X - C a)).prod).roots = M2 := Polynomial.roots_multiset_prod_X_sub_C M2
  rw [← h1, ← h2, heq]

end PlookupArgument

-- ============================================================================
-- Section 3: SHPlonk (BDFG20) Multi-Polynomial Multi-Point KZG Openings
-- ============================================================================

section SHPlonkKZG

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

private theorem eval_sum_poly {ι : Type*} (I : Finset ι)
    (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∑ i ∈ I, g i).eval x = ∑ i ∈ I, (g i).eval x := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons a s _ha ih => rw [Finset.sum_cons, eval_add, ih, Finset.sum_cons]

/-- KZG commitment to polynomial `f` at SRS secret `τ`: `Com(f) = [f(τ)] P1`. -/
def kzgCommit (bg : Type3BilinearGroup r G1 G2 GT) (τ : ZMod r) (f : Polynomial (ZMod r)) : G1 :=
  ecMul (f.eval τ) bg.P1

/-- SHPlonk Round-1 aggregated quotient polynomial:
    `W(X) = ∑_{i : Fin k} C (γ^i) * q_i(X)`. -/
noncomputable def shplonkQuotient {k : ℕ} (γ : ZMod r)
    (q : Fin k → Polynomial (ZMod r)) : Polynomial (ZMod r) :=
  ∑ i : Fin k, C (γ ^ (i : ℕ)) * q i

/-- **SHPlonk Round-1 Exact Quotient Identity**:
    Whenever `f_i - r_i = Z_{S_i} * q_i` and `Z_{S_i} * Z_cof_i = Z_T` for every `i : Fin k`,
    `Z_T * W = ∑ γ^i * Z_cof_i * (f_i - r_i)`. -/
theorem shplonk_quotient_exact {k : ℕ} (γ : ZMod r) (Z_T : Polynomial (ZMod r))
    (f rPoly Z_S Z_cof q : Fin k → Polynomial (ZMod r))
    (hdiv : ∀ i, f i - rPoly i = Z_S i * q i)
    (hfac : ∀ i, Z_S i * Z_cof i = Z_T) :
    Z_T * shplonkQuotient γ q =
      ∑ i : Fin k, C (γ ^ (i : ℕ)) * Z_cof i * (f i - rPoly i) := by
  dsimp only [shplonkQuotient]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [hdiv i, ← hfac i]
  ring

/-- SHPlonk Round-2 linearized polynomial at challenge `z`:
    `L(X) = (∑_{i : Fin k} C (γ^i * Z_cof_i(z)) * (f_i(X) - C (r_i(z)))) - C (Z_T(z)) * W(X)`. -/
noncomputable def shplonkLinearized {k : ℕ} (γ z : ZMod r) (Z_T W : Polynomial (ZMod r))
    (f rPoly Z_cof : Fin k → Polynomial (ZMod r)) : Polynomial (ZMod r) :=
  (∑ i : Fin k, C (γ ^ (i : ℕ) * (Z_cof i).eval z) * (f i - C ((rPoly i).eval z)))
    - C (Z_T.eval z) * W

/-- **SHPlonk Round-2 Vanishing at Challenge `z`**:
    `L.eval z = 0` for EVERY `γ, z : ZMod r`! -/
theorem shplonk_linearized_eval_zero {k : ℕ} (γ z : ZMod r) (Z_T : Polynomial (ZMod r))
    (f rPoly Z_S Z_cof q : Fin k → Polynomial (ZMod r))
    (hdiv : ∀ i, f i - rPoly i = Z_S i * q i)
    (hfac : ∀ i, Z_S i * Z_cof i = Z_T) :
    (shplonkLinearized γ z Z_T (shplonkQuotient γ q) f rPoly Z_cof).eval z = 0 := by
  dsimp only [shplonkLinearized]
  rw [eval_sub, eval_sum_poly, eval_mul, eval_C]
  have hq := congrArg (fun p : Polynomial (ZMod r) => p.eval z)
    (shplonk_quotient_exact γ Z_T f rPoly Z_S Z_cof q hdiv hfac)
  rw [eval_mul, eval_sum_poly] at hq
  rw [hq]
  have hsum_eq :
      (∑ i : Fin k, (C (γ ^ (i : ℕ) * (Z_cof i).eval z) * (f i - C ((rPoly i).eval z))).eval z) =
      (∑ i : Fin k, (C (γ ^ (i : ℕ)) * Z_cof i * (f i - rPoly i)).eval z) := by
    apply Finset.sum_congr rfl; intro i _
    simp only [eval_mul, eval_sub, eval_C]
  rw [hsum_eq, sub_self]

/-- **SHPlonk Exact `(X - z)` Divisibility**: `∃ W', L = (X - C z) * W'`. -/
theorem shplonk_linearized_div_X_sub_z {k : ℕ} (γ z : ZMod r) (Z_T : Polynomial (ZMod r))
    (f rPoly Z_S Z_cof q : Fin k → Polynomial (ZMod r))
    (hdiv : ∀ i, f i - rPoly i = Z_S i * q i)
    (hfac : ∀ i, Z_S i * Z_cof i = Z_T) :
    ∃ W' : Polynomial (ZMod r),
      shplonkLinearized γ z Z_T (shplonkQuotient γ q) f rPoly Z_cof =
        (X - C z) * W' := by
  have hroot : (shplonkLinearized γ z Z_T (shplonkQuotient γ q) f rPoly Z_cof).IsRoot z :=
    shplonk_linearized_eval_zero γ z Z_T f rPoly Z_S Z_cof q hdiv hfac
  exact Polynomial.dvd_iff_isRoot.mpr hroot

/-- Verifier's linearized commitment:
    `F_lin = (∑ [γ^i * Z_cof_i(z)] (C_i - [r_i(z)]P1)) - [Z_T(z)] W_com`. -/
def shplonkLinearizedCom {k : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (γ z : ZMod r) (Z_T : Polynomial (ZMod r))
    (rPoly Z_cof : Fin k → Polynomial (ZMod r))
    (C_com : Fin k → G1) (W_com : G1) : G1 :=
  (∑ i : Fin k, ecMul (γ ^ (i : ℕ) * (Z_cof i).eval z)
      (C_com i - ecMul ((rPoly i).eval z) bg.P1))
    - ecMul (Z_T.eval z) W_com

/-- **SHPlonk Single-Pairing Verification Equation**:
    `e(F_lin + [z] W'_com, P2) = e(W'_com, [τ] P2)`. -/
def shplonkVerify (bg : Type3BilinearGroup r G1 G2 GT) (tauP2 : G2) (z : ZMod r)
    (F_lin W'_com : G1) : Prop :=
  bg.e (F_lin + ecMul z W'_com) bg.P2 = bg.e W'_com tauP2

theorem shplonk_linearized_com_eq_kzg {k : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (τ γ z : ZMod r) (Z_T W : Polynomial (ZMod r))
    (f rPoly Z_cof : Fin k → Polynomial (ZMod r)) :
    shplonkLinearizedCom bg γ z Z_T rPoly Z_cof
      (fun i => kzgCommit bg τ (f i)) (kzgCommit bg τ W) =
      kzgCommit bg τ (shplonkLinearized γ z Z_T W f rPoly Z_cof) := by
  dsimp only [shplonkLinearizedCom, kzgCommit, shplonkLinearized]
  rw [eval_sub, eval_sum_poly, eval_mul, eval_C, ecMul_sub bg.P1 bg.hord1,
      ecMul_sum Finset.univ _ bg.P1 bg.hord1, ← ecMul_mul bg.P1 bg.hord1]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [← ecMul_sub bg.P1 bg.hord1, ← ecMul_mul bg.P1 bg.hord1]
  congr 1
  simp only [eval_mul, eval_sub, eval_C]

/-- **SHPlonk Single-Pairing Verification Completeness**:
    Honest commitments `(C_i, W_com, W'_com)` pass ONE single pairing check for ALL `k`
    polynomials and ALL distinct evaluation subsets `S_1, ..., S_k`! -/
theorem shplonk_single_pairing_completeness {k : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (τ γ z : ZMod r) (Z_T W' : Polynomial (ZMod r))
    (f rPoly Z_cof q : Fin k → Polynomial (ZMod r))
    (hW' : shplonkLinearized γ z Z_T (shplonkQuotient γ q) f rPoly Z_cof = (X - C z) * W') :
    shplonkVerify bg (ecMul τ bg.P2) z
      (shplonkLinearizedCom bg γ z Z_T rPoly Z_cof
        (fun i => kzgCommit bg τ (f i)) (kzgCommit bg τ (shplonkQuotient γ q)))
      (kzgCommit bg τ W') := by
  rw [shplonk_linearized_com_eq_kzg]
  dsimp only [shplonkVerify, kzgCommit]
  rw [hW', eval_mul, eval_sub, eval_X, eval_C, ← ecMul_mul bg.P1 bg.hord1,
      ← ecMul_add bg.P1 bg.hord1, e_ecMul_left bg, e_ecMul_both bg]
  congr 1
  ring

/-- **SHPlonk Non-Degeneracy Evaluation Soundness**:
    The single pairing check `shplonkVerify bg ([τ]P2) z ([l]P1) ([w']P1)` holds iff
    `l = (τ - z) * w'`. -/
theorem shplonk_verify_iff_eval (bg : Type3BilinearGroup r G1 G2 GT)
    (τ z l w' : ZMod r) :
    shplonkVerify bg (ecMul τ bg.P2) z (ecMul l bg.P1) (ecMul w' bg.P1) ↔
      l = (τ - z) * w' := by
  dsimp only [shplonkVerify]
  rw [← ecMul_mul bg.P1 bg.hord1 z w', ← ecMul_add bg.P1 bg.hord1,
      e_ecMul_left bg, e_ecMul_both bg]
  constructor
  · intro h
    have heq := e_target_injective bg (l + z * w') (w' * τ) h
    linear_combination heq
  · intro h
    congr 1
    linear_combination h

/-- **Two-Polynomial SHPlonk Batching Soundness (`≤ 1 / r` in `ℚ`)**:
    For two polynomials with nonzero cofactor evaluations `(c0 ≠ 0, c1 ≠ 0)` at `z`,
    if at least one claimed residual `e0` or `e1` is nonzero (`e0 ≠ 0 ∨ e1 ≠ 0`),
    then at most ONE round-1 aggregation scalar `γ ∈ ZMod r` causes `c0 * e0 + γ * (c1 * e1) = 0`! -/
theorem shplonk_two_poly_batch_soundness_le_inv_r (c0 c1 e0 e1 : ZMod r)
    (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hbad : e0 ≠ 0 ∨ e1 ≠ 0) :
    ((Finset.univ.filter (fun γ : ZMod r => c0 * e0 + γ * (c1 * e1) = 0)).card : ℚ) / (r : ℚ) ≤
      1 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (Fact.out : r.Prime).pos
  apply div_le_div_of_nonneg_right _ (le_of_lt hr_pos)
  suffices hcard : (Finset.univ.filter (fun γ : ZMod r => c0 * e0 + γ * (c1 * e1) = 0)).card ≤ 1 by
    exact_mod_cast hcard
  rw [Finset.card_le_one]
  intro γ1 h1 γ2 h2
  rw [Finset.mem_filter] at h1 h2
  by_cases he1 : e1 = 0
  · rcases hbad with hb0 | hb1
    · have h0 : c0 * e0 = 0 := by rw [he1, mul_zero, mul_zero, add_zero] at h1; exact h1.2
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hc0
      · exact absurd h hb0
    · exact absurd he1 hb1
  · have hce1 : c1 * e1 ≠ 0 := mul_ne_zero hc1 he1
    have hdiff : (γ1 - γ2) * (c1 * e1) = 0 := by linear_combination h1.2 - h2.2
    rcases mul_eq_zero.mp hdiff with h12 | hcontra
    · exact sub_eq_zero.mp h12
    · exact absurd hcontra hce1

end SHPlonkKZG

end PlookupSHPlonk
