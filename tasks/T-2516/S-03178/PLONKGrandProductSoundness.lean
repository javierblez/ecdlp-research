import Mathlib

/-!
# T-2516: PLONK Arithmetization, Grand-Product Permutation Argument (<= 2m/r Copy-Constraint Soundness),
# Zero-TVD Blinded Commitments, and <= k/r Batched Opening Soundness in Lean 4

Standalone Lean 4 + Mathlib formalization over prime-order elliptic-curve groups `[AddCommGroup G]`
(`r • P = 0`, `P ≠ 0`, prime `r`) and cyclic multiplicative evaluation domains `H = {ω^i | i : Fin n}`:

1. **Prime-Order Group Core & Vanishing Polynomial Factorization**:
   - `ecMul` scalar laws, trivial kernel, injectivity,
   - `vanishing_poly_factorization`: `X ^ n - 1 = ∏ i : Fin n, (X - C (ω ^ i.val))` for `n > 0`,
     `ω ^ n = 1`, and distinct `ω ^ i.val` on `Fin n`.
2. **PLONK Gate Arithmetization, Quotient Soundness & Evaluation Soundness**:
   - `plonkGatePoly = qL*a + qR*b + qO*c + qM*a*b + qC + pi`,
   - `plonk_gate_quotient_soundness` & `plonk_gate_quotient_completeness`:
     `(X^n - 1) ∣ plonkGatePoly ↔ ∀ i : Fin n, gate holds at ω^i`,
   - `plonk_eval_soundness_bound`: `Pr_{z ← ZMod r}[E(z) = 0] ≤ d / r` for `E ≠ 0`, `natDegree E ≤ d`.
3. **PLONK Grand-Product Permutation Argument & End-to-End `≤ 2m/r` Soundness**:
   - `plonk_grand_product_completeness`: copy-respecting `f` (`f (σ i) = f i`) satisfies equal
     grand products for ALL `(β, γ) : ZMod r × ZMod r`,
   - `plonk_accumulator_telescoping`: `Z m * ∏ den = Z 0 * ∏ num`,
   - `plonk_accumulator_boundary_soundness`: `Z 0 = 1 ∧ Z m = 1 → ∏ num = ∏ den`,
   - `plonk_honest_accumulator_wraparound`: honest prefix-product accumulator satisfies `Z 0 = 1`,
     `Z m = 1`, and every step recurrence,
   - `plonk_bad_beta_card_le`: bad-`β` collision count `≤ m`,
   - `plonk_good_beta_poly_ne_zero` & `plonk_good_beta_gamma_card_le`: for good `β`, the difference
     polynomial in `γ` is nonzero of degree `≤ m`, hence vanishes on `≤ m` values of `γ`,
   - `plonk_copy_constraint_soundness_2m_div_r`: end-to-end `≤ 2m / r` bound in `ℚ` over uniform
     `(β, γ) ∈ (ZMod r)^2` whenever `∃ i₀, f (σ i₀) ≠ f i₀`.
4. **Zero-TVD Blinded Commitment Hiding & `≤ k/r` Batched Opening Soundness**:
   - `commitBlindEquiv` and `plonk_blinded_commit_zero_tvd` (exact TVD `= 0` in `ℚ`),
   - `plonk_batched_opening_soundness` (`≤ k / r` over uniform batching challenge `v ∈ ZMod r`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace PLONKGrandProductSoundness

open Finset Polynomial

-- ============================================================================
-- Section 1: Prime-Order Group Core & Vanishing Polynomial Factorization
-- ============================================================================

section GroupAndDomain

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

/-- Distinct linear factors `X - C a` and `X - C b` (`a ≠ b`) are coprime in `(ZMod r)[X]`. -/
theorem isCoprime_X_sub_C {a b : ZMod r} (hne : a ≠ b) :
    IsCoprime (X - C a : Polynomial (ZMod r)) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * C (b - a) := by rw [map_sub]; ring
    _ = C ((b - a)⁻¹ * (b - a)) := (map_mul C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

/-- **Vanishing Polynomial Factorization Over Cyclic Evaluation Domain `H = {ω^i | i : Fin n}`**:
    For `n > 0`, `ω ^ n = 1`, and distinct powers `ω ^ i.val` on `Fin n`:
    `X ^ n - 1 = ∏ i : Fin n, (X - C (ω ^ i.val))` in `(ZMod r)[X]`. -/
theorem vanishing_poly_factorization (n : ℕ) (hn : 0 < n) (ω : ZMod r)
    (hωn : ω ^ n = 1) (hdist : Function.Injective (fun i : Fin n => ω ^ i.val)) :
    (X ^ n - 1 : Polynomial (ZMod r)) = ∏ i : Fin n, (X - C (ω ^ i.val)) := by
  let Z : Polynomial (ZMod r) := ∏ i : Fin n, (X - C (ω ^ i.val))
  let F : Polynomial (ZMod r) := X ^ n - 1
  have hZ_monic : Z.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hF_monic : F.Monic := by
    simpa [F] using Polynomial.monic_X_pow_sub_C (1 : ZMod r) (ne_of_gt hn)
  have hZ_deg : Z.natDegree = n := by
    dsimp only [Z]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hF_deg : F.natDegree = n := by
    dsimp only [F]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow n
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact hn
  have hdvd : Z ∣ F := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact isCoprime_X_sub_C (fun h => hij (hdist h))
    · intro i _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      simp only [F, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm i.val n, pow_mul, hωn, one_pow, sub_self]
  rcases hdvd with ⟨Q, hQ⟩
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hF_monic.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hdeg_mul := Polynomial.natDegree_mul hZ_monic.ne_zero hQ_ne
    rw [← hQ, hF_deg, hZ_deg] at hdeg_mul
    omega
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [Polynomial.leadingCoeff_mul, hF_monic.leadingCoeff, hZ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg]
    have hc0 : Q.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hQ_deg] using hQ_lc
    rw [hc0, map_one]
  change F = Z
  rw [hQ, hQ_one, mul_one]

end GroupAndDomain

-- ============================================================================
-- Section 2: PLONK Gate Arithmetization, Quotient Soundness & Eval Soundness
-- ============================================================================

section PLONKGateArithmetization

variable {r : ℕ} [Fact r.Prime]

/-- Standard PLONK gate polynomial `qL*a + qR*b + qO*c + qM*a*b + qC + pi`. -/
noncomputable def plonkGatePoly (qL qR qO qM qC a b c pi : Polynomial (ZMod r)) :
    Polynomial (ZMod r) :=
  qL * a + qR * b + qO * c + qM * a * b + qC + pi

/-- **PLONK Gate Quotient Soundness**:
    If `plonkGatePoly = qH * (X^n - 1)` and `ω^n = 1`, then the PLONK gate equation holds at
    EVERY domain row `x = ω^i` (`i : Fin n`). -/
theorem plonk_gate_quotient_soundness (n : ℕ) (ω : ZMod r) (hωn : ω ^ n = 1)
    (qL qR qO qM qC a b c pi qH : Polynomial (ZMod r))
    (hdiv : plonkGatePoly qL qR qO qM qC a b c pi = qH * (X ^ n - 1)) (i : Fin n) :
    let x := ω ^ i.val
    qL.eval x * a.eval x + qR.eval x * b.eval x + qO.eval x * c.eval x +
    qM.eval x * a.eval x * b.eval x + qC.eval x + pi.eval x = 0 := by
  have hev := congrArg (Polynomial.eval (ω ^ i.val)) hdiv
  simp only [plonkGatePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev
  rw [← pow_mul, mul_comm i.val n, pow_mul, hωn, one_pow, sub_self, mul_zero] at hev
  exact hev

/-- **PLONK Gate Quotient Completeness**:
    If the PLONK gate equation vanishes on every domain point `ω^i` (`i : Fin n`) of a cyclic
    domain (`n > 0`, `ω^n = 1`, distinct `ω^i`), then `∃ qH, plonkGatePoly = qH * (X^n - 1)`. -/
theorem plonk_gate_quotient_completeness (n : ℕ) (hn : 0 < n) (ω : ZMod r)
    (hωn : ω ^ n = 1) (hdist : Function.Injective (fun i : Fin n => ω ^ i.val))
    (qL qR qO qM qC a b c pi : Polynomial (ZMod r))
    (hrows : ∀ i : Fin n,
      let x := ω ^ i.val
      qL.eval x * a.eval x + qR.eval x * b.eval x + qO.eval x * c.eval x +
      qM.eval x * a.eval x * b.eval x + qC.eval x + pi.eval x = 0) :
    ∃ qH : Polynomial (ZMod r),
      plonkGatePoly qL qR qO qM qC a b c pi = qH * (X ^ n - 1) := by
  have hdvd : (∏ i : Fin n, (X - C (ω ^ i.val))) ∣ plonkGatePoly qL qR qO qM qC a b c pi := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact isCoprime_X_sub_C (fun h => hij (hdist h))
    · intro i _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      simpa [plonkGatePoly, Polynomial.eval_add, Polynomial.eval_mul] using hrows i
  rw [← vanishing_poly_factorization n hn ω hωn hdist] at hdvd
  rcases hdvd with ⟨qH, hqH⟩
  exact ⟨qH, by rw [hqH, mul_comm]⟩

/-- **Exact `≤ d/r` Polynomial Evaluation Soundness Bound in `ℚ`**:
    Any nonzero error polynomial `E ∈ (ZMod r)[X]` of degree `≤ d` vanishes on at most `d`
    points of `ZMod r`, so `Pr_{z ← ZMod r}[E(z) = 0] ≤ d / r`. -/
theorem plonk_eval_soundness_bound (E : Polynomial (ZMod r)) (d : ℕ)
    (hE : E ≠ 0) (hdeg : E.natDegree ≤ d) :
    ((Finset.univ.filter (fun z : ZMod r => E.eval z = 0)).card : ℚ) / (r : ℚ) ≤
    (d : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hsub : Finset.univ.filter (fun z : ZMod r => E.eval z = 0) ⊆ E.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hE]
    exact hz
  have hcard : (Finset.univ.filter (fun z : ZMod r => E.eval z = 0)).card ≤ d := by
    calc (Finset.univ.filter (fun z : ZMod r => E.eval z = 0)).card
        ≤ E.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ E.roots.card := Multiset.toFinset_card_le E.roots
      _ ≤ E.natDegree := Polynomial.card_roots' E
      _ ≤ d := hdeg
  have hq : ((Finset.univ.filter (fun z : ZMod r => E.eval z = 0)).card : ℚ) ≤ (d : ℚ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hq (le_of_lt hr_pos)

end PLONKGateArithmetization

-- ============================================================================
-- Section 3: PLONK Grand-Product Permutation Argument & <= 2m/r Soundness
-- ============================================================================

section GrandProductPermutation

variable {r : ℕ} [Fact r.Prime]

/-- PLONK grand-product numerator factor `f_i + β * id_i + γ`. -/
def plonkNum {m : ℕ} (f idTag : Fin m → ZMod r) (β γ : ZMod r) (i : Fin m) : ZMod r :=
  f i + β * idTag i + γ

/-- PLONK grand-product denominator factor `f_i + β * id_{σ(i)} + γ`. -/
def plonkDen {m : ℕ} (f idTag : Fin m → ZMod r) (σ : Equiv.Perm (Fin m))
    (β γ : ZMod r) (i : Fin m) : ZMod r :=
  f i + β * idTag (σ i) + γ

/-- **PLONK Grand-Product Permutation Completeness**:
    Whenever wire assignment `f` respects copy permutation `σ` (`∀ i, f (σ i) = f i`),
    the numerator and denominator grand products are IDENTICAL for ALL `(β, γ) ∈ (ZMod r)^2`! -/
theorem plonk_grand_product_completeness {m : ℕ} (f idTag : Fin m → ZMod r)
    (σ : Equiv.Perm (Fin m)) (hcopy : ∀ i : Fin m, f (σ i) = f i) (β γ : ZMod r) :
    (∏ i : Fin m, plonkNum f idTag β γ i) = ∏ i : Fin m, plonkDen f idTag σ β γ i := by
  symm
  refine Fintype.prod_equiv σ _ _ ?_
  intro i
  unfold plonkNum plonkDen
  rw [hcopy i]

/-- **Recursive Accumulator Telescoping**:
    Any accumulator sequence `Z : Fin (m + 1) → ZMod r` satisfying the step recurrence
    `Z (i + 1) * den i = Z i * num i` for all `i : Fin m` telescopes to
    `Z m * (∏ i, den i) = Z 0 * (∏ i, num i)`. -/
theorem plonk_accumulator_telescoping {m : ℕ} (num den : Fin m → ZMod r)
    (Z : Fin (m + 1) → ZMod r)
    (hstep : ∀ i : Fin m, Z i.succ * den i = Z i.castSucc * num i) :
    Z ⟨m, Nat.lt_succ_self m⟩ * (∏ i : Fin m, den i) =
    Z ⟨0, Nat.zero_lt_succ m⟩ * (∏ i : Fin m, num i) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m),
      Z ⟨k, Nat.lt_succ_of_le hk⟩ * (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), den i) =
      Z ⟨0, Nat.zero_lt_succ m⟩ * (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), num i) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun i : Fin m => i.val < 0) = ∅ := by
        ext i; simp
      simp [hempty]
    | succ k ih =>
      intro hk
      let idx : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin m => i.val < k) := by
        simp [idx]
      have hfilt : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
        omega
      rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
      have hst := hstep idx
      have hsucc : idx.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      have hcast : idx.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      rw [hsucc, hcast] at hst
      calc Z ⟨k + 1, Nat.lt_succ_of_le hk⟩ * (den idx * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), den i)
          = (Z ⟨k + 1, Nat.lt_succ_of_le hk⟩ * den idx) * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), den i := by ring
        _ = (Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ * num idx) * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), den i := by rw [hst]
        _ = num idx * (Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), den i) := by ring
        _ = num idx * (Z ⟨0, Nat.zero_lt_succ m⟩ * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), num i) := by rw [ih (Nat.le_of_succ_le hk)]
        _ = Z ⟨0, Nat.zero_lt_succ m⟩ * (num idx * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), num i) := by ring
  have hfull := hprefix m (le_refl m)
  have huniv : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
    ext i; simp [i.isLt]
  rw [huniv] at hfull
  exact hfull

/-- **Accumulator Boundary + Step Soundness**:
    If `Z 0 = 1`, `Z m = 1`, and the step recurrence holds, then the grand products MUST match:
    `∏ i, num i = ∏ i, den i`. -/
theorem plonk_accumulator_boundary_soundness {m : ℕ} (num den : Fin m → ZMod r)
    (Z : Fin (m + 1) → ZMod r)
    (hZ0 : Z ⟨0, Nat.zero_lt_succ m⟩ = 1)
    (hZm : Z ⟨m, Nat.lt_succ_self m⟩ = 1)
    (hstep : ∀ i : Fin m, Z i.succ * den i = Z i.castSucc * num i) :
    (∏ i : Fin m, num i) = ∏ i : Fin m, den i := by
  have htel := plonk_accumulator_telescoping num den Z hstep
  rw [hZ0, hZm, one_mul, one_mul] at htel
  exact htel.symm

/-- Honest prefix-product PLONK accumulator `Z_k = (∏_{i < k} num_i) * (∏_{i < k} den_i)⁻¹`. -/
def honestAccumulator {m : ℕ} (num den : Fin m → ZMod r) (k : Fin (m + 1)) : ZMod r :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k.val), num i) *
  (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k.val), den i)⁻¹

/-- **Honest Accumulator Wrap-Around & Step Completeness**:
    Whenever all denominators are nonzero and `∏ num = ∏ den`, `honestAccumulator` satisfies
    `Z_0 = 1`, `Z_m = 1`, and `Z_{i+1} * den_i = Z_i * num_i` for every `i : Fin m`! -/
theorem plonk_honest_accumulator_wraparound {m : ℕ} (num den : Fin m → ZMod r)
    (hden : ∀ i : Fin m, den i ≠ 0) (heq : (∏ i : Fin m, num i) = ∏ i : Fin m, den i) :
    honestAccumulator num den ⟨0, Nat.zero_lt_succ m⟩ = 1 ∧
    honestAccumulator num den ⟨m, Nat.lt_succ_self m⟩ = 1 ∧
    ∀ i : Fin m, honestAccumulator num den i.succ * den i =
                 honestAccumulator num den i.castSucc * num i := by
  refine ⟨?_, ?_, ?_⟩
  · unfold honestAccumulator
    have hempty : Finset.univ.filter (fun i : Fin m => i.val < 0) = ∅ := by ext i; simp
    simp [hempty]
  · unfold honestAccumulator
    have huniv : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
      ext i; simp [i.isLt]
    rw [huniv, heq]
    have hprod_ne : (∏ i : Fin m, den i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hden i)
    exact mul_inv_cancel₀ hprod_ne
  · intro i
    unfold honestAccumulator
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin m => j.val < i.val) := by simp
    have hfilt : Finset.univ.filter (fun j : Fin m => j.val < i.succ.val) =
        insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.val_succ]
      omega
    rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem, Fin.val_castSucc]
    rw [mul_inv]
    have hdi : (den i)⁻¹ * den i = 1 := inv_mul_cancel₀ (hden i)
    calc (num i * ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), num j) *
          ((den i)⁻¹ * (∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), den j)⁻¹) *
          den i
        = (num i * ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), num j) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), den j)⁻¹ *
          ((den i)⁻¹ * den i) := by ring
      _ = (∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), num j) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), den j)⁻¹ * num i := by
          rw [hdi]; ring

/-- Bad-`β` collision predicate for a copy violation at `i₀` (`f (σ i₀) ≠ f i₀`):
    some wire `i` collides with `(f i₀, idTag (σ i₀))` under challenge `β`. -/
abbrev isBadBeta {m : ℕ} (f idTag : Fin m → ZMod r) (σ : Equiv.Perm (Fin m))
    (i₀ : Fin m) (β : ZMod r) : Prop :=
  ∃ i : Fin m, f i + β * idTag i = f i₀ + β * idTag (σ i₀)

/-- **Bad-`β` Collision Count Bound (`≤ m`)**:
    When `idTag` is injective and `f (σ i₀) ≠ f i₀`, at most `m` values of `β ∈ ZMod r`
    satisfy `isBadBeta f idTag σ i₀ β` (each `i ≠ σ i₀` determines at most one `β`, and
    `i = σ i₀` admits zero solutions!). -/
theorem plonk_bad_beta_card_le {m : ℕ} (f idTag : Fin m → ZMod r) (σ : Equiv.Perm (Fin m))
    (hid : Function.Injective idTag) (i₀ : Fin m) (hviol : f (σ i₀) ≠ f i₀) :
    (Finset.univ.filter (fun β : ZMod r => isBadBeta f idTag σ i₀ β)).card ≤ m := by
  have hsub :
      Finset.univ.filter (fun β : ZMod r => isBadBeta f idTag σ i₀ β) ⊆
      Finset.univ.biUnion (fun i : Fin m =>
        Finset.univ.filter (fun β : ZMod r => f i + β * idTag i = f i₀ + β * idTag (σ i₀))) := by
    intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    rcases hβ with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ β, hi⟩⟩
  have hper : ∀ i : Fin m,
      (Finset.univ.filter (fun β : ZMod r => f i + β * idTag i = f i₀ + β * idTag (σ i₀))).card ≤ 1 := by
    intro i
    by_cases heq : i = σ i₀
    · subst heq
      have hempty : Finset.univ.filter (fun β : ZMod r =>
          f (σ i₀) + β * idTag (σ i₀) = f i₀ + β * idTag (σ i₀)) = ∅ := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact hviol (add_right_cancel h)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le 1
    · have htag_ne : idTag i - idTag (σ i₀) ≠ 0 :=
        sub_ne_zero.mpr (fun h => heq (hid h))
      apply Finset.card_le_one.mpr
      intro β1 h1 β2 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hmul : (β1 - β2) * (idTag i - idTag (σ i₀)) = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right htag_ne)
  calc (Finset.univ.filter (fun β : ZMod r => isBadBeta f idTag σ i₀ β)).card
      ≤ (Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.filter (fun β : ZMod r =>
            f i + β * idTag i = f i₀ + β * idTag (σ i₀)))).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin m, (Finset.univ.filter (fun β : ZMod r =>
          f i + β * idTag i = f i₀ + β * idTag (σ i₀))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum (fun i _ => hper i)
    _ = m := by simp

/-- Difference polynomial in `γ` (`X`) for fixed `β`:
    `E_β(X) = ∏_i (X + C(f_i + β*id_i)) - ∏_i (X + C(f_i + β*id_{σ(i)}))`. -/
noncomputable def grandProdDiffPoly {m : ℕ} (f idTag : Fin m → ZMod r)
    (σ : Equiv.Perm (Fin m)) (β : ZMod r) : Polynomial (ZMod r) :=
  (∏ i : Fin m, (X + C (f i + β * idTag i))) -
  (∏ i : Fin m, (X + C (f i + β * idTag (σ i))))

/-- Evaluating `grandProdDiffPoly` at `γ` equals `∏ plonkNum - ∏ plonkDen`. -/
theorem eval_grandProdDiffPoly {m : ℕ} (f idTag : Fin m → ZMod r)
    (σ : Equiv.Perm (Fin m)) (β γ : ZMod r) :
    (grandProdDiffPoly f idTag σ β).eval γ =
    (∏ i : Fin m, plonkNum f idTag β γ i) - (∏ i : Fin m, plonkDen f idTag σ β γ i) := by
  unfold grandProdDiffPoly plonkNum plonkDen
  rw [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_prod]
  congr 1 <;>
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring

/-- **Good-`β` Nonzero Polynomial & Degree `≤ m`**:
    For any good `β` (`¬ isBadBeta f idTag σ i₀ β`), `grandProdDiffPoly f idTag σ β` is
    NONZERO and has `natDegree ≤ m`. -/
theorem plonk_good_beta_poly_ne_zero {m : ℕ} (f idTag : Fin m → ZMod r)
    (σ : Equiv.Perm (Fin m)) (i₀ : Fin m) (β : ZMod r)
    (hgood : ¬ isBadBeta f idTag σ i₀ β) :
    grandProdDiffPoly f idTag σ β ≠ 0 ∧ (grandProdDiffPoly f idTag σ β).natDegree ≤ m := by
  refine ⟨?_, ?_⟩
  · intro hzero
    let γ₀ : ZMod r := -(f i₀ + β * idTag (σ i₀))
    have hev0 : (grandProdDiffPoly f idTag σ β).eval γ₀ = 0 := by rw [hzero, Polynomial.eval_zero]
    rw [eval_grandProdDiffPoly] at hev0
    have hden0 : (∏ i : Fin m, plonkDen f idTag σ β γ₀ i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      unfold plonkDen
      dsimp only [γ₀]
      ring
    rw [hden0, sub_zero] at hev0
    have hnum_ne : (∏ i : Fin m, plonkNum f idTag β γ₀ i) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      unfold plonkNum
      dsimp only [γ₀]
      intro hfac
      apply hgood
      refine ⟨i, ?_⟩
      linear_combination hfac
    exact hnum_ne hev0
  · unfold grandProdDiffPoly
    have h1 : (∏ i : Fin m, (X + C (f i + β * idTag i) : Polynomial (ZMod r))).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)]
      simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have h2 : (∏ i : Fin m, (X + C (f i + β * idTag (σ i)) : Polynomial (ZMod r))).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)]
      simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    exact (Polynomial.natDegree_sub_le _ _).trans (by rw [h1, h2, max_self])

/-- **Good-`β` False-Acceptance Count in `γ` (`≤ m`)**:
    For any good `β`, at most `m` values of `γ ∈ ZMod r` satisfy equal grand products. -/
theorem plonk_good_beta_gamma_card_le {m : ℕ} (f idTag : Fin m → ZMod r)
    (σ : Equiv.Perm (Fin m)) (i₀ : Fin m) (β : ZMod r)
    (hgood : ¬ isBadBeta f idTag σ i₀ β) :
    (Finset.univ.filter (fun γ : ZMod r =>
      (∏ i : Fin m, plonkNum f idTag β γ i) = ∏ i : Fin m, plonkDen f idTag σ β γ i)).card ≤ m := by
  have ⟨hE_ne, hE_deg⟩ := plonk_good_beta_poly_ne_zero f idTag σ i₀ β hgood
  have hsub :
      Finset.univ.filter (fun γ : ZMod r =>
        (∏ i : Fin m, plonkNum f idTag β γ i) = ∏ i : Fin m, plonkDen f idTag σ β γ i) ⊆
      (grandProdDiffPoly f idTag σ β).roots.toFinset := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hE_ne, Polynomial.IsRoot, eval_grandProdDiffPoly]
    exact sub_eq_zero.mpr hγ
  calc (Finset.univ.filter (fun γ : ZMod r =>
          (∏ i : Fin m, plonkNum f idTag β γ i) = ∏ i : Fin m, plonkDen f idTag σ β γ i)).card
      ≤ (grandProdDiffPoly f idTag σ β).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (grandProdDiffPoly f idTag σ β).roots.card := Multiset.toFinset_card_le _
    _ ≤ (grandProdDiffPoly f idTag σ β).natDegree := Polynomial.card_roots' _
    _ ≤ m := hE_deg

/-- **End-to-End PLONK Copy-Constraint Soundness (`≤ 2m / r` Over `(ZMod r)^2`)**:
    Whenever `idTag` is injective and `f` violates ANY copy constraint (`∃ i₀, f (σ i₀) ≠ f i₀`),
    the probability over uniform `(β, γ) ∈ (ZMod r)^2` that the numerator and denominator grand
    products collide is at most `2 * m / r` in `ℚ`! -/
theorem plonk_copy_constraint_soundness_2m_div_r {m : ℕ} (f idTag : Fin m → ZMod r)
    (σ : Equiv.Perm (Fin m)) (hid : Function.Injective idTag)
    (hviol : ∃ i₀ : Fin m, f (σ i₀) ≠ f i₀) :
    ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
      (∏ i : Fin m, plonkNum f idTag p.1 p.2 i) =
      ∏ i : Fin m, plonkDen f idTag σ p.1 p.2 i)).card : ℚ) / ((r : ℚ) ^ 2) ≤
    (2 * (m : ℚ)) / (r : ℚ) := by
  rcases hviol with ⟨i₀, hi₀⟩
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  let S := Finset.univ.filter (fun p : ZMod r × ZMod r =>
    (∏ i : Fin m, plonkNum f idTag p.1 p.2 i) = ∏ i : Fin m, plonkDen f idTag σ p.1 p.2 i)
  let Bbad := Finset.univ.filter (fun β : ZMod r => isBadBeta f idTag σ i₀ β)
  let Bgood := Finset.univ.filter (fun β : ZMod r => ¬ isBadBeta f idTag σ i₀ β)
  let Sbad := Bbad ×ˢ (Finset.univ : Finset (ZMod r))
  let Sgood := Bgood.biUnion (fun β =>
    (Finset.univ.filter (fun γ : ZMod r =>
      (∏ i : Fin m, plonkNum f idTag β γ i) = ∏ i : Fin m, plonkDen f idTag σ β γ i)).map
      ⟨fun γ => (β, γ), fun _ _ h => congrArg Prod.snd h⟩)
  have hsub : S ⊆ Sbad ∪ Sgood := by
    intro ⟨β, γ⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hbad : isBadBeta f idTag σ i₀ β
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ β, hbad⟩, Finset.mem_univ γ⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ β, hbad⟩, ?_⟩
      exact Finset.mem_map.mpr ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hp⟩, rfl⟩
  have hbad_card : Sbad.card ≤ m * r := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card]
    exact Nat.mul_le_mul_right r (plonk_bad_beta_card_le f idTag σ hid i₀ hi₀)
  have hgood_card : Sgood.card ≤ r * m := by
    calc Sgood.card
        ≤ ∑ β ∈ Bgood, ((Finset.univ.filter (fun γ : ZMod r =>
            (∏ i : Fin m, plonkNum f idTag β γ i) =
            ∏ i : Fin m, plonkDen f idTag σ β γ i)).map
            ⟨fun γ => (β, γ), fun _ _ h => congrArg Prod.snd h⟩).card := Finset.card_biUnion_le
      _ = ∑ β ∈ Bgood, (Finset.univ.filter (fun γ : ZMod r =>
            (∏ i : Fin m, plonkNum f idTag β γ i) =
            ∏ i : Fin m, plonkDen f idTag σ β γ i)).card := by
          apply Finset.sum_congr rfl; intro β _; exact Finset.card_map _
      _ ≤ ∑ _β ∈ Bgood, m := by
          apply Finset.sum_le_sum
          intro β hβ
          simp only [Bgood, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
          exact plonk_good_beta_gamma_card_le f idTag σ i₀ β hβ
      _ = Bgood.card * m := by simp
      _ ≤ r * m := by
          apply Nat.mul_le_mul_right m
          calc Bgood.card ≤ (Finset.univ : Finset (ZMod r)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = r := by rw [Finset.card_univ, ZMod.card]
  have hS_card : S.card ≤ 2 * m * r := by
    calc S.card ≤ (Sbad ∪ Sgood).card := Finset.card_le_card hsub
      _ ≤ Sbad.card + Sgood.card := Finset.card_union_le Sbad Sgood
      _ ≤ m * r + r * m := Nat.add_le_add hbad_card hgood_card
      _ = 2 * m * r := by ring
  have hq : (S.card : ℚ) ≤ 2 * (m : ℚ) * (r : ℚ) := by exact_mod_cast hS_card
  calc (S.card : ℚ) / ((r : ℚ) ^ 2)
      ≤ (2 * (m : ℚ) * (r : ℚ)) / ((r : ℚ) ^ 2) := div_le_div_of_nonneg_right hq (by positivity)
    _ = (2 * (m : ℚ)) / (r : ℚ) := by field_simp [ne_of_gt hr_pos]

end GrandProductPermutation

-- ============================================================================
-- Section 4: Zero-TVD Blinded Commitments & <= k/r Batched Opening Soundness
-- ============================================================================

section HidingAndBatching

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Blinded Pedersen/KZG commitment `[v]P + [b]([h_sc]P)`. -/
def blindedCommit (P : G) (h_sc v b : ZMod r) : G :=
  ecMul v P + ecMul b (ecMul h_sc P)

/-- Explicit blinding-shift bijection `b ↦ b + (v0 - v1) * h_sc⁻¹` on `ZMod r`. -/
def commitBlindEquiv (h_sc v0 v1 : ZMod r) : ZMod r ≃ ZMod r where
  toFun b := b + (v0 - v1) * h_sc⁻¹
  invFun b' := b' - (v0 - v1) * h_sc⁻¹
  left_inv b := by ring
  right_inv b' := by ring

/-- Shifted blinding transforms a commitment to `v1` into the EXACT commitment to `v0`. -/
theorem blindedCommit_shift (P : G) (hordP : r • P = 0) (h_sc v0 v1 b : ZMod r) (hh : h_sc ≠ 0) :
    blindedCommit P h_sc v1 (commitBlindEquiv h_sc v0 v1 b) = blindedCommit P h_sc v0 b := by
  unfold blindedCommit
  dsimp only [commitBlindEquiv, Equiv.coe_fn_mk]
  rw [← ecMul_mul P hordP _ h_sc, ← ecMul_mul P hordP b h_sc,
      ← ecMul_add P hordP, ← ecMul_add P hordP]
  congr 1
  have hcancel : (v0 - v1) * h_sc⁻¹ * h_sc = v0 - v1 := by
    rw [mul_assoc, inv_mul_cancel₀ hh, mul_one]
  linear_combination hcancel

/-- **Exact Zero-TVD Blinded Commitment Hiding**:
    For ANY `h_sc ≠ 0`, ANY two committed values `v0, v1 : ZMod r`, and ANY distinguisher
    `D : G → Bool`, the statistical distance (TVD in `ℚ`) between `blindedCommit P h_sc v0 b`
    and `blindedCommit P h_sc v1 b` over uniform `b ∈ ZMod r` is `0`! -/
theorem plonk_blinded_commit_zero_tvd (P : G) (hordP : r • P = 0) (h_sc v0 v1 : ZMod r)
    (hh : h_sc ≠ 0) (D : G → Bool) :
    |(((Finset.univ.filter (fun b : ZMod r => D (blindedCommit P h_sc v0 b) = true)).card : ℚ) /
        (r : ℚ)) -
     (((Finset.univ.filter (fun b : ZMod r => D (blindedCommit P h_sc v1 b) = true)).card : ℚ) /
        (r : ℚ))| = 0 := by
  let e := commitBlindEquiv h_sc v0 v1
  have hcard :
      (Finset.univ.filter (fun b : ZMod r => D (blindedCommit P h_sc v0 b) = true)).card =
      (Finset.univ.filter (fun b : ZMod r => D (blindedCommit P h_sc v1 b) = true)).card := by
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [blindedCommit_shift P hordP h_sc v0 v1 b hh]
      exact hb
    · intro a _ b _ hab; exact e.injective hab
    · intro b' hb'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
      refine ⟨e.symm b', ?_, e.apply_symm_apply b'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsh := blindedCommit_shift P hordP h_sc v0 v1 (e.symm b') hh
      rw [e.apply_symm_apply b'] at hsh
      rw [← hsh]
      exact hb'
  rw [hcard, sub_self, abs_zero]

/-- **Exact `≤ k / r` Batched Linear-Combination Opening Soundness**:
    Given `k + 1` opening errors `e : Fin (k + 1) → ZMod r` where at least one opening is false
    (`∃ j₀, e j₀ ≠ 0`), the random linear combination `∑_{j=0}^k e_j * v^j` vanishes with
    probability at most `k / r` over uniform batching challenge `v ∈ ZMod r`! -/
theorem plonk_batched_opening_soundness (k : ℕ) (e : Fin (k + 1) → ZMod r)
    (hfalse : ∃ j₀ : Fin (k + 1), e j₀ ≠ 0) :
    ((Finset.univ.filter (fun v : ZMod r =>
      (∑ j : Fin (k + 1), e j * v ^ j.val) = 0)).card : ℚ) / (r : ℚ) ≤
    (k : ℚ) / (r : ℚ) := by
  let B : Polynomial (ZMod r) := ∑ j : Fin (k + 1), C (e j) * X ^ j.val
  have hB_eval : ∀ v : ZMod r, B.eval v = ∑ j : Fin (k + 1), e j * v ^ j.val := by
    intro v
    unfold B
    change (Polynomial.evalRingHom v) _ = _
    simp [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom]
  have hB_ne : B ≠ 0 := by
    rcases hfalse with ⟨j₀, hj₀⟩
    intro h0
    have hcoeff : B.coeff j₀.val = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcalc : B.coeff j₀.val = e j₀ := by
      unfold B
      change (Polynomial.lcoeff (ZMod r) j₀.val) _ = _
      rw [map_sum]
      rw [Finset.sum_eq_single j₀]
      · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hne
        have hv : j.val ≠ j₀.val := fun h => hne (Fin.ext h)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hv.symm]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    exact hj₀ (hcalc.symm.trans hcoeff)
  have hB_deg : B.natDegree ≤ k := by
    unfold B
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.mp j.isLt
  have hfilt :
      Finset.univ.filter (fun v : ZMod r => (∑ j : Fin (k + 1), e j * v ^ j.val) = 0) =
      Finset.univ.filter (fun v : ZMod r => B.eval v = 0) := by
    ext v
    simp [hB_eval v]
  rw [hfilt]
  exact plonk_eval_soundness_bound B k hB_ne hB_deg

end HidingAndBatching

end PLONKGrandProductSoundness
