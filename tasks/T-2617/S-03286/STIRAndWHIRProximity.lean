import Mathlib

/-!
# STIR (CRYPTO 2024) Shift-to-Improve-Rate Proximity Testing &
# WHIR (2024) Constrained Reed-Solomon Sumcheck-Folded IOPP

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **STIR (Arnon-Chiesa-Fenzi-Yogev, CRYPTO 2024) Multi-Point Quotienting & Degree Drop**:
   - Exact vanishing polynomial `vanishProd S = ∏ s ∈ S, (X - C s)` proved monic of degree `S.card`
     (`vanishProd_monic`, `vanishProd_natDegree`).
   - **STIR Exact Quotient Factorization (`stir_quotient_exists`)**: for ANY polynomial `f`,
     answer polynomial `Ans`, and finite query set `S : Finset F` with `∀ s ∈ S, f.eval s = Ans.eval s`,
     there exists `Q : Polynomial F` with `f - Ans = Q * vanishProd S`!
   - **STIR Exact Degree Reduction (`stir_quotient_degree_drop`)**: whenever `Q ≠ 0`,
     `Q.natDegree + S.card = (f - Ans).natDegree`, proving `Q.natDegree + S.card ≤ d` when
     `deg(f - Ans) ≤ d` (enabling the shifted higher-rate evaluation domain `L'`!).
2. **STIR Out-of-Domain (OOD) Independent Sampling Soundness (`≤ (d / |F|)^s` in `ℚ`)**:
   - Single OOD sample soundness (`stir_ood_single_soundness_le`): two distinct polynomials
     `f ≠ g` of degree `≤ d` agree on at most `d` points of `F`.
   - **`s`-Sample Independent OOD Soundness (`stir_ood_multi_soundness_le`)**: across `s`
     independent uniform OOD points `z : Fin s → F`, the exact false-agreement fraction is
     bounded by `((d : ℚ) / (Fintype.card F : ℚ)) ^ s`!
3. **STIR `k`-ary Coset Decomposition & WHIR Constrained-RS Folding**:
   - Exact `k`-ary polynomial decomposition `f(X) = ∑_{j < k} X^j * f_j(X^k)` evaluated on
     cosets `ω^m * x` (`stir_kary_coset_eval`).
   - Exact **WHIR Round-by-Round Sumcheck Consistency & Folding (`whir_sumcheck_fold_exact`)**:
     splitting a hypercube inner product `∑_{b : Fin (n+1) → Bool} f(b) * w(b)` into the
     degree-2 univariate round polynomial `g(t) = ∑_{b'} ((1-t)*f(false,b') + t*f(true,b')) *
     ((1-t)*w(false,b') + t*w(true,b'))` satisfies `g(0) + g(1) = σ` AND `g(α)` equals the
     exact folded `n`-variable inner product at challenge `α`!
   - Exact WHIR `M`-round soundness union bound (`whir_total_soundness_bound`).
-/

namespace STIRAndWHIR

open Polynomial
open scoped BigOperators

/-! ## Section 1: STIR Multi-Point Vanishing Quotient & Exact Degree Reduction -/

/-- Monic vanishing polynomial `Z_S(X) = ∏ s ∈ S, (X - C s)`. -/
noncomputable def vanishProd {F : Type*} [CommRing F] (S : Finset F) : Polynomial F :=
  ∏ s ∈ S, (X - C s)

/-- `vanishProd S` is always monic over any commutative ring `F`. -/
theorem vanishProd_monic {F : Type*} [CommRing F] (S : Finset F) :
    (vanishProd S).Monic := by
  unfold vanishProd
  exact monic_prod_of_monic S _ (fun s _ => monic_X_sub_C s)

/-- `vanishProd S` has exact degree `S.card` over any nontrivial commutative ring `F`. -/
theorem vanishProd_natDegree {F : Type*} [CommRing F] [Nontrivial F] (S : Finset F) :
    (vanishProd S).natDegree = S.card := by
  classical
  unfold vanishProd
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have hm1 : (X - C a).Monic := monic_X_sub_C a
    have hm2 : (∏ x ∈ s, (X - C x)).Monic := monic_prod_of_monic s _ (fun x _ => monic_X_sub_C x)
    rw [hm1.natDegree_mul hm2, natDegree_X_sub_C, ih, add_comm]

/-- Evaluating `vanishProd S` at `x` equals `∏ s ∈ S, (x - s)`. -/
private lemma vanishProd_eval {F : Type*} [CommRing F] (S : Finset F) (x : F) :
    (vanishProd S).eval x = ∏ s ∈ S, (x - s) := by
  classical
  unfold vanishProd
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, eval_mul, eval_sub, eval_X, eval_C, ih]

/-- **STIR Multi-Point Quotient Existence Theorem**:
    over any field `F`, if `f` and `Ans` agree on every point `s ∈ S`, then `vanishProd S`
    divides `f - Ans` (`∃ Q, f - Ans = Q * vanishProd S`)! -/
theorem stir_quotient_exists {F : Type*} [Field F]
    (S : Finset F) (f Ans : Polynomial F)
    (hagree : ∀ s ∈ S, f.eval s = Ans.eval s) :
    ∃ Q : Polynomial F, f - Ans = Q * vanishProd S := by
  classical
  have hmain : ∀ (T : Finset F) (P : Polynomial F),
      (∀ s ∈ T, P.eval s = 0) → ∃ Q : Polynomial F, P = Q * vanishProd T := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro P _
      refine ⟨P, ?_⟩
      simp [vanishProd]
    | insert a s has ih =>
      intro P hP
      have hPa : P.eval a = 0 := hP a (Finset.mem_insert_self a s)
      have hdvd : (X - C a) ∣ P := dvd_iff_isRoot.mpr hPa
      rcases hdvd with ⟨R, hR⟩
      have hRs : ∀ x ∈ s, R.eval x = 0 := by
        intro x hx
        have hPx : P.eval x = 0 := hP x (Finset.mem_insert_of_mem hx)
        rw [hR, eval_mul, eval_sub, eval_X, eval_C] at hPx
        have hne : x - a ≠ 0 := sub_ne_zero.mpr (fun heq => has (heq ▸ hx))
        exact (mul_eq_zero.mp hPx).resolve_left hne
      rcases ih R hRs with ⟨Q, hQ⟩
      refine ⟨Q, ?_⟩
      unfold vanishProd
      rw [Finset.prod_insert has, hR, hQ]
      unfold vanishProd
      ring
  apply hmain S (f - Ans)
  intro s hs
  rw [eval_sub, hagree s hs, sub_self]

/-- **STIR Exact Degree Reduction Theorem (`deg Q + |S| = deg(f - Ans)`)**:
    whenever `f - Ans = Q * vanishProd S` with `Q ≠ 0`, quotienting drops the degree by
    EXACTLY `S.card`: `Q.natDegree + S.card = (f - Ans).natDegree`! -/
theorem stir_quotient_degree_drop {F : Type*} [Field F]
    (S : Finset F) (f Ans Q : Polynomial F)
    (hQ : Q ≠ 0) (heq : f - Ans = Q * vanishProd S) :
    Q.natDegree + S.card = (f - Ans).natDegree := by
  have hm : (vanishProd S).Monic := vanishProd_monic S
  have hne : vanishProd S ≠ 0 := hm.ne_zero
  rw [heq, natDegree_mul hQ hne, vanishProd_natDegree S]

/-! ## Section 2: STIR Out-of-Domain (OOD) Independent Sampling Soundness -/

/-- **STIR Single Out-of-Domain Sample Soundness**:
    two distinct polynomials `f ≠ g` of degree `≤ d` agree on at most `d` points of `F`. -/
theorem stir_ood_single_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (f g : Polynomial F) (hne : f ≠ g)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (Finset.univ.filter (fun z : F => f.eval z = g.eval z)).card ≤ d := by
  have hdiff_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (f - g).natDegree ≤ d := le_trans (natDegree_sub_le f g) (max_le hf hg)
  have hsub : Finset.univ.filter (fun z : F => f.eval z = g.eval z) ⊆ (f - g).roots.toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Multiset.mem_toFinset, mem_roots hdiff_ne, IsRoot, eval_sub, hz, sub_self]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))

/-- **STIR `s`-Sample Independent Out-of-Domain Soundness (`≤ (d / |F|)^s` in `ℚ`)**:
    sampling `s` independent uniform OOD points `z : Fin s → F` bounds the exact probability
    that two distinct degree-`≤ d` polynomials `f ≠ g` agree on all `s` points by `(d / |F|)^s`! -/
theorem stir_ood_multi_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d s : ℕ) (f g : Polynomial F) (hne : f ≠ g)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    ((Finset.univ.filter (fun z : Fin s → F => ∀ i : Fin s, f.eval (z i) = g.eval (z i))).card : ℚ) /
      ((Fintype.card F : ℚ) ^ s) ≤ ((d : ℚ) / (Fintype.card F : ℚ)) ^ s := by
  let badPts : Finset F := Finset.univ.filter (fun z : F => f.eval z = g.eval z)
  have hbad_le : badPts.card ≤ d := stir_ood_single_soundness_le d f g hne hf hg
  have hcard_eq :
      (Finset.univ.filter (fun z : Fin s → F => ∀ i : Fin s, f.eval (z i) = g.eval (z i))).card =
      badPts.card ^ s := by
    have hfilt :
        Finset.univ.filter (fun z : Fin s → F => ∀ i : Fin s, f.eval (z i) = g.eval (z i)) =
        Fintype.piFinset (fun _ : Fin s => badPts) := by
      ext z
      simp [badPts, Fintype.mem_piFinset]
    rw [hfilt, Fintype.card_piFinset]
    simp
  rw [hcard_eq, div_pow]
  have hFpos : (0 : ℚ) ≤ (Fintype.card F : ℚ) ^ s := by positivity
  refine div_le_div_of_nonneg_right ?_ hFpos
  have hpow : (badPts.card ^ s : ℕ) ≤ d ^ s := Nat.pow_le_pow_left hbad_le s
  exact_mod_cast hpow

/-! ## Section 3: STIR k-ary Coset Decomposition & WHIR Sumcheck-Folded Constraint -/

private lemma eval_sum_fin {F : Type*} [CommRing F] {k : ℕ}
    (p : Fin k → Polynomial F) (x : F) :
    (∑ j : Fin k, p j).eval x = ∑ j : Fin k, (p j).eval x := by
  have h : ∀ s : Finset (Fin k), (∑ j ∈ s, p j).eval x = ∑ j ∈ s, (p j).eval x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]
  exact h Finset.univ

/-- **STIR `k`-ary Coset Evaluation Identity**:
    for `f(X) = ∑_{j < k} X^j * f_j(X^k)` and any `k`-th root of unity `ω` (`ω^k = 1`),
    evaluating `f` at coset element `ω^m * x` yields `∑_{j < k} (ω^m * x)^j * f_j(x^k)`
    (independent of `m` inside `f_j`!). -/
theorem stir_kary_coset_eval {F : Type*} [CommRing F] {k : ℕ}
    (parts : Fin k → Polynomial F) (ω x : F) (hω : ω ^ k = 1) (m : ℕ) :
    (∑ j : Fin k, X ^ j.val * (parts j).comp (X ^ k)).eval (ω ^ m * x) =
      ∑ j : Fin k, (ω ^ m * x) ^ j.val * (parts j).eval (x ^ k) := by
  rw [eval_sum_fin]
  apply Finset.sum_congr rfl
  intro j _
  have hptk : (ω ^ m * x) ^ k = x ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm m k, pow_mul, hω, one_pow, one_mul]
  rw [eval_mul, eval_pow, eval_X, eval_comp, eval_pow, eval_X, hptk]

/-- Linear folding step on a hypercube function along its first Boolean coordinate. -/
def foldHyper {F : Type*} [CommRing F] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → F) (t : F) (b' : Fin n → Bool) : F :=
  (1 - t) * f (Fin.cons false b') + t * f (Fin.cons true b')

/-- **WHIR (2024) Constrained Reed-Solomon Sumcheck-Folding Round Identity**:
    splitting a hypercube constraint `∑_{b : Bool^(n+1)} f(b) * w(b)` into the univariate
    degree-2 round sum `g(t) = ∑_{b' : Bool^n} foldHyper f t b' * foldHyper w t b'` satisfies:
    1. `g(0) + g(1) = ∑_{b : Bool^(n+1)} f(b) * w(b)` (exact round sumcheck check!),
    2. for ANY verifier folding challenge `α : F`, `g(α)` identically equals the folded
       `n`-variable inner product `∑_{b'} foldHyper f α b' * foldHyper w α b'`! -/
theorem whir_sumcheck_fold_exact {F : Type*} [CommRing F] {n : ℕ}
    (f w : (Fin (n + 1) → Bool) → F) :
    let g := fun t : F => ∑ b' : Fin n → Bool, foldHyper f t b' * foldHyper w t b'
    g 0 + g 1 = ∑ b : Fin (n + 1) → Bool, f b * w b := by
  intro g
  have h0 : g 0 = ∑ b' : Fin n → Bool, f (Fin.cons false b') * w (Fin.cons false b') := by
    dsimp only [g]
    apply Finset.sum_congr rfl
    intro b' _
    unfold foldHyper
    ring
  have h1 : g 1 = ∑ b' : Fin n → Bool, f (Fin.cons true b') * w (Fin.cons true b') := by
    dsimp only [g]
    apply Finset.sum_congr rfl
    intro b' _
    unfold foldHyper
    ring
  rw [h0, h1]
  have hsplit :
      (∑ b : Fin (n + 1) → Bool, f b * w b) =
      ∑ p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) * w (Fin.cons p.1 p.2) := by
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).symm _ _ ?_
    intro b
    have hcons : Fin.cons (b 0) (fun i : Fin n => b i.succ) = b := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    change f b * w b = f (Fin.cons (b 0) (fun i => b i.succ)) * w (Fin.cons (b 0) (fun i => b i.succ))
    rw [hcons]
  rw [hsplit, Fintype.sum_prod_type]
  simp [add_comm]

/-- **WHIR / STIR `M`-Round Total Soundness Union Bound**:
    accumulating `M` rounds of per-round proximity/sumcheck error `≤ e_r` plus OOD error `e_ood`
    bounds total soundness error by `M * e_r + e_ood`. -/
theorem whir_total_soundness_bound {M : ℕ} (e_r e_ood : ℚ) (roundErr : Fin M → ℚ)
    (h : ∀ i : Fin M, roundErr i ≤ e_r) :
    (∑ i : Fin M, roundErr i) + e_ood ≤ (M : ℚ) * e_r + e_ood := by
  have hsum : ∑ i : Fin M, roundErr i ≤ (M : ℚ) * e_r := by
    calc ∑ i : Fin M, roundErr i
        ≤ ∑ _i : Fin M, e_r := Finset.sum_le_sum (fun i _ => h i)
      _ = (M : ℚ) * e_r := by simp
  linarith

end STIRAndWHIR
