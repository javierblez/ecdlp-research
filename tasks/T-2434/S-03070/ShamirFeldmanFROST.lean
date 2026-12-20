import Mathlib

/-!
# T-2434: Shamir Secret Sharing Perfect Secrecy, Feldman VSS / Joint DKG Soundness,
and FROST Two-Nonce Threshold Schnorr ECDLP Reduction in Lean 4

Standalone Mathlib formalization using strictly standard core axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` / `axiom` / `native_decide`.

Sections:
1. Exact Lagrange basis polynomials and interpolation over `ZMod r` (`[Fact (Nat.Prime r)]`)
2. Shamir `(t, n)` information-theoretic perfect secrecy via explicit additive bijection
   for any coalition `|T| < t` with `0 ∉ T`, giving identical rational posterior likelihoods `1 / r`
3. Prime-order elliptic-curve group arithmetic in any `[AddCommGroup G]` with `r • P = 0` and `P ≠ 0`,
   Feldman VSS completeness, zero-false-acceptance cheater detection, Lagrange-in-the-exponent
   public-key reconstruction, and multi-dealer joint DKG aggregation
4. FROST two-nonce binding (`k_i = d_i + ρ_i * e_i`) `t`-of-`n` threshold Schnorr completeness,
   individual partial-signature accountability / identifiable abort, and exact two-transcript
   special-soundness ECDLP extraction explicitly requiring prime-order subgroup check `r • Q = 0`
-/

open Polynomial Finset

namespace ShamirFeldmanFROST

/-! ## 1. Exact Lagrange Basis Polynomials and Interpolation over `ZMod r` -/

section Lagrange

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Lagrange basis polynomial `L_{S, i}(X) = ∏_{j ∈ S \ {i}} (i - j)⁻¹ * (X - j)`. -/
noncomputable def lagrangeBasis (S : Finset (ZMod r)) (i : ZMod r) : (ZMod r)[X] :=
  ∏ j ∈ S.erase i, C ((i - j)⁻¹) * (X - C j)

/-- Lagrange interpolating polynomial on `S` matching values `y : ZMod r → ZMod r`. -/
noncomputable def lagrangeInterp (S : Finset (ZMod r)) (y : ZMod r → ZMod r) : (ZMod r)[X] :=
  ∑ i ∈ S, C (y i) * lagrangeBasis S i

/-- Lagrange interpolation coefficient at `0`: `λ_{S, i} = L_{S, i}(0)`. -/
noncomputable def lagrangeCoeffAtZero (S : Finset (ZMod r)) (i : ZMod r) : ZMod r :=
  (lagrangeBasis S i).eval 0

theorem lagrangeBasis_eval (S : Finset (ZMod r)) (i x : ZMod r) :
    (lagrangeBasis S i).eval x = ∏ j ∈ S.erase i, (i - j)⁻¹ * (x - j) := by
  unfold lagrangeBasis
  change (Polynomial.evalRingHom x) (∏ j ∈ S.erase i, C ((i - j)⁻¹) * (X - C j)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  simp

theorem lagrangeCoeffAtZero_eq_prod (S : Finset (ZMod r)) (i : ZMod r) :
    lagrangeCoeffAtZero S i = ∏ j ∈ S.erase i, (i - j)⁻¹ * (-j) := by
  unfold lagrangeCoeffAtZero
  rw [lagrangeBasis_eval]
  refine Finset.prod_congr rfl ?_
  intro j _
  ring

/-- Kronecker delta (diagonal): `L_{S, i}(i) = 1`. -/
theorem lagrangeBasis_eval_self (S : Finset (ZMod r)) (i : ZMod r) :
    (lagrangeBasis S i).eval i = 1 := by
  rw [lagrangeBasis_eval]
  refine Finset.prod_eq_one ?_
  intro j hj
  have hne : i - j ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm
  exact inv_mul_cancel₀ hne

/-- Kronecker delta (off-diagonal): `L_{S, i}(j) = 0` for `j ∈ S` with `j ≠ i`. -/
theorem lagrangeBasis_eval_of_ne (S : Finset (ZMod r)) {i j : ZMod r}
    (hj : j ∈ S) (hne : j ≠ i) :
    (lagrangeBasis S i).eval j = 0 := by
  rw [lagrangeBasis_eval]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hj⟩) ?_
  simp

/-- Full Kronecker delta property on `S`. -/
theorem lagrangeBasis_kronecker (S : Finset (ZMod r)) {i j : ZMod r} (hj : j ∈ S) :
    (lagrangeBasis S i).eval j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp [lagrangeBasis_eval_self]
  · simp [h, lagrangeBasis_eval_of_ne S hj h]

/-- Degree bound for a finite product of linear polynomials. -/
theorem natDegree_prod_linear_le {α : Type*} (s : Finset α) (c a : α → ZMod r) :
    (∏ j ∈ s, (C (c j) * (X - C (a j)) : (ZMod r)[X])).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j s' hj ih
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hlin : (C (c j) * (X - C (a j)) : (ZMod r)[X]).natDegree ≤ 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    omega

theorem lagrangeBasis_natDegree_le (S : Finset (ZMod r)) {i : ZMod r} (hi : i ∈ S) :
    (lagrangeBasis S i).natDegree ≤ S.card - 1 := by
  unfold lagrangeBasis
  have h := natDegree_prod_linear_le (S.erase i) (fun j => (i - j)⁻¹) (fun j => j)
  rw [Finset.card_erase_of_mem hi] at h
  exact h

theorem lagrangeBasis_natDegree_lt (S : Finset (ZMod r)) {i : ZMod r} (hi : i ∈ S) :
    (lagrangeBasis S i).natDegree < S.card := by
  have hle := lagrangeBasis_natDegree_le S hi
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

theorem lagrangeInterp_eval (S : Finset (ZMod r)) (y : ZMod r → ZMod r) {j : ZMod r}
    (hj : j ∈ S) :
    (lagrangeInterp S y).eval j = y j := by
  unfold lagrangeInterp
  change (Polynomial.evalRingHom j) (∑ i ∈ S, C (y i) * lagrangeBasis S i) = y j
  rw [map_sum]
  have hterm : ∀ i ∈ S, (Polynomial.evalRingHom j) (C (y i) * lagrangeBasis S i) =
      if i = j then y j else 0 := by
    intro i _
    simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, lagrangeBasis_kronecker S hj]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  simp [hj]

theorem lagrangeInterp_natDegree_le (S : Finset (ZMod r)) (y : ZMod r → ZMod r) :
    (lagrangeInterp S y).natDegree ≤ S.card - 1 := by
  unfold lagrangeInterp
  have hgen : ∀ T : Finset (ZMod r), T ⊆ S →
      (∑ i ∈ T, C (y i) * lagrangeBasis S i).natDegree ≤ S.card - 1 := by
    intro T
    classical
    refine Finset.induction_on T ?_ ?_
    · intro _; simp
    · intro i T' hi ih hsub
      rw [Finset.sum_insert hi]
      have hiS : i ∈ S := hsub (Finset.mem_insert_self i T')
      have hT'S : T' ⊆ S := Finset.Subset.trans (Finset.subset_insert i T') hsub
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (ih hT'S))
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact lagrangeBasis_natDegree_le S hiS
  exact hgen S (Finset.Subset.refl S)

theorem lagrangeInterp_natDegree_lt (S : Finset (ZMod r)) (y : ZMod r → ZMod r) (hS : S.Nonempty) :
    (lagrangeInterp S y).natDegree < S.card := by
  have hle := lagrangeInterp_natDegree_le S y
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  omega

/-- Any polynomial of degree `< |S|` vanishing on all of `S` is identically zero. -/
theorem poly_eq_zero_of_eval_zero_on (S : Finset (ZMod r)) (p : (ZMod r)[X])
    (hdeg : p.natDegree < S.card) (hzero : ∀ i ∈ S, p.eval i = 0) :
    p = 0 := by
  by_contra hp
  have hsub : S ⊆ p.roots.toFinset := by
    intro i hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hzero i hi
  have hcard : S.card ≤ p.natDegree :=
    calc S.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- Uniqueness of degree `< |S|` interpolation on `S`. -/
theorem poly_unique_on_finset (S : Finset (ZMod r)) (p q : (ZMod r)[X])
    (hp : p.natDegree < S.card) (hq : q.natDegree < S.card)
    (heq : ∀ i ∈ S, p.eval i = q.eval i) :
    p = q := by
  have hdeg : (p - q).natDegree < S.card :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le p q) (max_lt hp hq)
  have hzero : ∀ i ∈ S, (p - q).eval i = 0 := by
    intro i hi
    simp [heq i hi]
  exact sub_eq_zero.mp (poly_eq_zero_of_eval_zero_on S (p - q) hdeg hzero)

/-- Exact polynomial reconstruction: any polynomial `f` of degree `< |S|` equals its
Lagrange interpolant on `S`. -/
theorem lagrange_poly_reconstruction (S : Finset (ZMod r)) (hS : S.Nonempty) (f : (ZMod r)[X])
    (hf : f.natDegree < S.card) :
    lagrangeInterp S (fun i => f.eval i) = f := by
  refine poly_unique_on_finset S _ f (lagrangeInterp_natDegree_lt S _ hS) hf ?_
  intro i hi
  exact lagrangeInterp_eval S (fun j => f.eval j) hi

/-- Exact secret reconstruction at `0`: `∑_{i ∈ S} f(i) * λ_{S, i} = f(0)`. -/
theorem lagrange_secret_reconstruction_at_zero (S : Finset (ZMod r)) (hS : S.Nonempty)
    (f : (ZMod r)[X]) (hf : f.natDegree < S.card) :
    ∑ i ∈ S, f.eval i * lagrangeCoeffAtZero S i = f.eval 0 := by
  have hpoly := congrArg (fun p : (ZMod r)[X] => p.eval 0) (lagrange_poly_reconstruction S hS f hf)
  unfold lagrangeInterp at hpoly
  change (Polynomial.evalRingHom 0) (∑ i ∈ S, C (f.eval i) * lagrangeBasis S i) = f.eval 0 at hpoly
  rw [map_sum] at hpoly
  rw [← hpoly]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [lagrangeCoeffAtZero]

/-- Sum of Lagrange coefficients at `0` equals `1` for every nonempty subset `S`. -/
theorem lagrangeCoeffAtZero_sum_eq_one (S : Finset (ZMod r)) (hS : S.Nonempty) :
    ∑ i ∈ S, lagrangeCoeffAtZero S i = 1 := by
  have hpos : (1 : (ZMod r)[X]).natDegree < S.card := by
    simp [Finset.card_pos.mpr hS]
  have h := lagrange_secret_reconstruction_at_zero S hS 1 hpos
  simpa using h

end Lagrange

/-! ## 2. Shamir `(t, n)` Information-Theoretic Perfect Secrecy -/

section ShamirSecrecy

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Degree `< t` polynomial built from coefficient vector `a : Fin t → ZMod r`. -/
noncomputable def polyOfCoeffs {t : ℕ} (a : Fin t → ZMod r) : (ZMod r)[X] :=
  ∑ k : Fin t, C (a k) * X ^ (k.1)

/-- Direct evaluation of a degree `< t` coefficient vector at point `x`. -/
def evalCoeffs {t : ℕ} (a : Fin t → ZMod r) (x : ZMod r) : ZMod r :=
  ∑ k : Fin t, a k * x ^ (k.1)

theorem polyOfCoeffs_eval {t : ℕ} (a : Fin t → ZMod r) (x : ZMod r) :
    (polyOfCoeffs a).eval x = evalCoeffs a x := by
  unfold polyOfCoeffs evalCoeffs
  change (Polynomial.evalRingHom x) (∑ k : Fin t, C (a k) * X ^ (k.1)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp

theorem polyOfCoeffs_natDegree_lt {t : ℕ} (ht : 0 < t) (a : Fin t → ZMod r) :
    (polyOfCoeffs a).natDegree < t := by
  unfold polyOfCoeffs
  have hgen : ∀ s : Finset (Fin t),
      (∑ k ∈ s, C (a k) * (X : (ZMod r)[X]) ^ (k.1)).natDegree < t := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa using ht
    · intro k s' hk ih
      rw [Finset.sum_insert hk]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ih)
      have hterm : (C (a k) * (X : (ZMod r)[X]) ^ (k.1)).natDegree ≤ k.1 :=
        calc (C (a k) * (X : (ZMod r)[X]) ^ (k.1)).natDegree
            ≤ (C (a k) : (ZMod r)[X]).natDegree + ((X : (ZMod r)[X]) ^ (k.1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + k.1 := Nat.add_le_add (by rw [Polynomial.natDegree_C])
              (Polynomial.natDegree_X_pow_le k.1)
          _ = k.1 := zero_add _
      exact lt_of_le_of_lt hterm k.2
  exact hgen Finset.univ

theorem polyOfCoeffs_eval_zero {t : ℕ} (ht : 0 < t) (a : Fin t → ZMod r) :
    evalCoeffs a 0 = a ⟨0, ht⟩ := by
  unfold evalCoeffs
  have hterm : ∀ k : Fin t, a k * (0 : ZMod r) ^ (k.1) = if k = ⟨0, ht⟩ then a ⟨0, ht⟩ else 0 := by
    intro k
    by_cases hk : k = ⟨0, ht⟩
    · subst hk; simp
    · have hk0 : k.1 ≠ 0 := fun h0 => hk (Fin.ext h0)
      simp [hk, zero_pow hk0]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp

theorem evalCoeffs_add {t : ℕ} (a b : Fin t → ZMod r) (x : ZMod r) :
    evalCoeffs (fun k => a k + b k) x = evalCoeffs a x + evalCoeffs b x := by
  unfold evalCoeffs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

/-- Any polynomial `p` of degree `< t` is exactly recovered by `polyOfCoeffs` of its first `t`
coefficients. -/
theorem polyOfCoeffs_of_natDegree_lt {t : ℕ} (p : (ZMod r)[X]) (hp : p.natDegree < t) :
    polyOfCoeffs (fun k : Fin t => p.coeff k.1) = p := by
  ext n
  unfold polyOfCoeffs
  change (Polynomial.lcoeff (ZMod r) n) (∑ k : Fin t, C (p.coeff k.1) * X ^ (k.1)) = p.coeff n
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ k : Fin t, (C (p.coeff k.1) * (X : (ZMod r)[X]) ^ (k.1)).coeff n =
      if k.1 = n then p.coeff n else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : n = k.1
    · subst h; simp
    · have h' : k.1 ≠ n := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  by_cases hn : n < t
  · have heq : (∑ k : Fin t, if k.1 = n then p.coeff n else 0) =
        ∑ k : Fin t, if k = ⟨n, hn⟩ then p.coeff n else 0 := by
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases h : k = ⟨n, hn⟩
      · subst h; simp
      · have h1 : k.1 ≠ n := fun h0 => h (Fin.ext h0)
        simp [h, h1]
    rw [heq]
    simp
  · have hzero : ∀ k : Fin t, (if k.1 = n then p.coeff n else 0) = 0 := by
      intro k
      have hne : k.1 ≠ n := by have := k.2; omega
      simp [hne]
    rw [Finset.sum_eq_zero (fun k _ => hzero k)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Vanishing polynomial `V_T(X) = ∏_{j ∈ T} (X - j)` for a coalition `T`. -/
noncomputable def vanishPoly (T : Finset (ZMod r)) : (ZMod r)[X] :=
  ∏ j ∈ T, (X - C j)

theorem vanishPoly_eval (T : Finset (ZMod r)) (x : ZMod r) :
    (vanishPoly T).eval x = ∏ j ∈ T, (x - j) := by
  unfold vanishPoly
  change (Polynomial.evalRingHom x) (∏ j ∈ T, (X - C j)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  simp

theorem vanishPoly_eval_mem_eq_zero (T : Finset (ZMod r)) {j : ZMod r} (hj : j ∈ T) :
    (vanishPoly T).eval j = 0 := by
  rw [vanishPoly_eval]
  exact Finset.prod_eq_zero hj (sub_self j)

theorem vanishPoly_eval_zero_ne_zero (T : Finset (ZMod r)) (h0 : (0 : ZMod r) ∉ T) :
    (vanishPoly T).eval 0 ≠ 0 := by
  rw [vanishPoly_eval]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  have hne : j ≠ 0 := fun h => h0 (h ▸ hj)
  simpa using hne

theorem vanishPoly_natDegree_le (T : Finset (ZMod r)) :
    (vanishPoly T).natDegree ≤ T.card := by
  have h := natDegree_prod_linear_le T (fun _ => (1 : ZMod r)) (fun j => j)
  have heq : (∏ j ∈ T, (C (1 : ZMod r) * (X - C j) : (ZMod r)[X])) = vanishPoly T := by
    unfold vanishPoly
    refine Finset.prod_congr rfl ?_
    intro j _
    simp
  rwa [heq] at h

/-- Explicit additive shift vector `δ(T, s1, s2)` corresponding to
`((s2 - s1) / V_T(0)) * V_T(X)`. -/
noncomputable def shamirShiftVec (t : ℕ) (T : Finset (ZMod r)) (s1 s2 : ZMod r) : Fin t → ZMod r :=
  fun k => (C ((s2 - s1) / (vanishPoly T).eval 0) * vanishPoly T).coeff k.1

theorem shamirShiftVec_eval (t : ℕ) (T : Finset (ZMod r)) (hT : T.card < t)
    (s1 s2 x : ZMod r) :
    evalCoeffs (shamirShiftVec t T s1 s2) x =
      ((s2 - s1) / (vanishPoly T).eval 0) * (vanishPoly T).eval x := by
  let q : (ZMod r)[X] := C ((s2 - s1) / (vanishPoly T).eval 0) * vanishPoly T
  have hdeg : q.natDegree < t := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact lt_of_le_of_lt (vanishPoly_natDegree_le T) hT
  rw [← polyOfCoeffs_eval]
  have hrec : polyOfCoeffs (shamirShiftVec t T s1 s2) = q :=
    polyOfCoeffs_of_natDegree_lt q hdeg
  rw [hrec]
  simp [q]

theorem shamirShiftVec_zero_coord {t : ℕ} (ht : 0 < t) (T : Finset (ZMod r))
    (hT : T.card < t) (h0 : (0 : ZMod r) ∉ T) (s1 s2 : ZMod r) :
    shamirShiftVec t T s1 s2 ⟨0, ht⟩ = s2 - s1 := by
  have h := shamirShiftVec_eval t T hT s1 s2 0
  rw [polyOfCoeffs_eval_zero ht] at h
  rw [h, div_mul_cancel₀ (s2 - s1) (vanishPoly_eval_zero_ne_zero T h0)]

theorem shamirShiftVec_eval_coalition (t : ℕ) (T : Finset (ZMod r))
    (hT : T.card < t) (s1 s2 : ZMod r) {j : ZMod r} (hj : j ∈ T) :
    evalCoeffs (shamirShiftVec t T s1 s2) j = 0 := by
  rw [shamirShiftVec_eval t T hT s1 s2 j, vanishPoly_eval_mem_eq_zero T hj, mul_zero]

/-- Finset of all degree `< t` coefficient vectors consistent with secret `s` and
coalition shares `y` on `T`. -/
def consistentShares (t : ℕ) (ht : 0 < t) (T : Finset (ZMod r))
    (y : ZMod r → ZMod r) (s : ZMod r) : Finset (Fin t → ZMod r) :=
  Finset.univ.filter (fun a : Fin t → ZMod r => a ⟨0, ht⟩ = s ∧ ∀ j ∈ T, evalCoeffs a j = y j)

/-- Finset of all degree `< t` coefficient vectors consistent with coalition shares `y` on `T`
(across all possible secrets). -/
def allConsistentShares (t : ℕ) (T : Finset (ZMod r)) (y : ZMod r → ZMod r) :
    Finset (Fin t → ZMod r) :=
  Finset.univ.filter (fun a : Fin t → ZMod r => ∀ j ∈ T, evalCoeffs a j = y j)

/-- **Shamir Perfect Secrecy (Explicit Additive Bijection)**: for any coalition `|T| < t`
with `0 ∉ T`, any view `y`, and any two candidate secrets `s1, s2`, the shift
`a ↦ a + shamirShiftVec t T s1 s2` is a bijection from `consistentShares ... s1` onto
`consistentShares ... s2`. -/
theorem shamir_perfect_secrecy_card_eq {t : ℕ} (ht : 0 < t) (T : Finset (ZMod r))
    (hT : T.card < t) (h0 : (0 : ZMod r) ∉ T) (y : ZMod r → ZMod r) (s1 s2 : ZMod r) :
    (consistentShares t ht T y s1).card = (consistentShares t ht T y s2).card := by
  let δ := shamirShiftVec t T s1 s2
  refine Finset.card_bij (fun a _ => fun k => a k + δ k) ?_ ?_ ?_
  · intro a ha
    simp only [consistentShares, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨?_, ?_⟩
    · rw [ha.1]; dsimp only [δ]; rw [shamirShiftVec_zero_coord ht T hT h0 s1 s2]; ring
    · intro j hj
      rw [evalCoeffs_add, ha.2 j hj]; dsimp only [δ]
      rw [shamirShiftVec_eval_coalition t T hT s1 s2 hj, add_zero]
  · intro a1 _ a2 _ h
    ext k
    have hk := congrFun h k
    linear_combination hk
  · intro b hb
    simp only [consistentShares, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨fun k => b k - δ k, ?_, ?_⟩
    · simp only [consistentShares, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [hb.1]; dsimp only [δ]; rw [shamirShiftVec_zero_coord ht T hT h0 s1 s2]; ring
      · intro j hj
        have hsub : evalCoeffs (fun k => b k - δ k) j = evalCoeffs b j - evalCoeffs δ j := by
          have := evalCoeffs_add (fun k => b k - δ k) δ j
          have heq : (fun k => b k - δ k + δ k) = b := by ext k; ring
          rw [heq] at this
          linear_combination -this
        rw [hsub, hb.2 j hj]; dsimp only [δ]
        rw [shamirShiftVec_eval_coalition t T hT s1 s2 hj, sub_zero]
    · ext k; ring

/-- Partition of `allConsistentShares` by secret value `s ∈ ZMod r`. -/
theorem allConsistentShares_card_eq_mul {t : ℕ} (ht : 0 < t) (T : Finset (ZMod r))
    (hT : T.card < t) (h0 : (0 : ZMod r) ∉ T) (y : ZMod r → ZMod r) (s0 : ZMod r) :
    (allConsistentShares t T y).card = r * (consistentShares t ht T y s0).card := by
  have hbi : allConsistentShares t T y =
      (Finset.univ : Finset (ZMod r)).biUnion (fun s => consistentShares t ht T y s) := by
    ext a
    simp only [allConsistentShares, consistentShares, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨a ⟨0, ht⟩, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [hbi, Finset.card_biUnion]
  · have hcongr : ∀ s ∈ (Finset.univ : Finset (ZMod r)),
        (consistentShares t ht T y s).card = (consistentShares t ht T y s0).card :=
      fun s _ => shamir_perfect_secrecy_card_eq ht T hT h0 y s s0
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  · intro s1 _ s2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    simp only [consistentShares, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact hne (ha1.1.symm.trans ha2.1)

/-- **Identical Rational Posterior Likelihoods (`Pr[S = s | view = y] = 1 / r`)**:
for any two candidate secrets `s1, s2`, the rational posterior likelihoods are identical;
moreover, whenever the coalition view `y` is realizable (`0 < |allConsistentShares|`),
every candidate secret has exact rational posterior `1 / r`. -/
theorem shamir_posterior_likelihood_eq_rat {t : ℕ} (ht : 0 < t) (T : Finset (ZMod r))
    (hT : T.card < t) (h0 : (0 : ZMod r) ∉ T) (y : ZMod r → ZMod r) (s1 s2 : ZMod r) :
    ((consistentShares t ht T y s1).card : ℚ) / ((allConsistentShares t T y).card : ℚ) =
    ((consistentShares t ht T y s2).card : ℚ) / ((allConsistentShares t T y).card : ℚ) := by
  rw [shamir_perfect_secrecy_card_eq ht T hT h0 y s1 s2]

theorem shamir_posterior_eq_inv_r_rat {t : ℕ} (ht : 0 < t) (T : Finset (ZMod r))
    (hT : T.card < t) (h0 : (0 : ZMod r) ∉ T) (y : ZMod r → ZMod r) (s : ZMod r)
    (hreal : 0 < (consistentShares t ht T y s).card) :
    ((consistentShares t ht T y s).card : ℚ) / ((allConsistentShares t T y).card : ℚ) =
      1 / (r : ℚ) := by
  rw [allConsistentShares_card_eq_mul ht T hT h0 y s]
  push_cast
  have hc : ((consistentShares t ht T y s).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hreal)
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  field_simp

end ShamirSecrecy

/-! ## 3. Prime-Order Elliptic-Curve Group Arithmetic, Feldman VSS, and Joint DKG -/

section PrimeOrderGroup

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication of a group point `Q : G` by `k : ZMod r`, defined as `k.val • Q`. -/
def ecMul (k : ZMod r) (Q : G) : G := k.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr1 : 1 < r := Nat.Prime.one_lt Fact.out
  simp [ecMul, ZMod.val_one'' hr1.ne']

omit [Fact (Nat.Prime r)] in
/-- Modular reduction lemma: `(n : ℕ) • Q = (n % r) • Q` whenever `r • Q = 0`. -/
theorem nsmul_mod_eq (Q : G) (hQ : r • Q = 0) (n : ℕ) :
    n • Q = (n % r) • Q := by
  have hdiv : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  conv_lhs => rw [hdiv]
  rw [add_nsmul, mul_nsmul, hQ, smul_zero, zero_add]

theorem ecMul_natCast (Q : G) (hQ : r • Q = 0) (n : ℕ) :
    ecMul (n : ZMod r) Q = n • Q := by
  unfold ecMul
  rw [ZMod.val_natCast, ← nsmul_mod_eq Q hQ n]

theorem ecMul_add (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, ← nsmul_mod_eq Q hQ (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, ← nsmul_mod_eq Q hQ (a.val * b.val), mul_comm, mul_nsmul]

theorem ecMul_neg (Q : G) (hQ : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  have h := ecMul_add Q hQ a (-a)
  rw [add_neg_cancel, ecMul_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem ecMul_sub (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hQ, ecMul_neg Q hQ, sub_eq_add_neg]

theorem ecMul_sum {ι : Type*} (Q : G) (hQ : r • Q = 0) (s : Finset ι) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ecMul_zero]
  · intro i s' hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ecMul_add Q hQ, ih]

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point (k : ZMod r) (Q1 Q2 : G) :
    ecMul k (Q1 + Q2) = ecMul k Q1 + ecMul k Q2 :=
  nsmul_add Q1 Q2 k.val

omit [Fact (Nat.Prime r)] in
theorem ecMul_sum_points {ι : Type*} (k : ZMod r) (s : Finset ι) (f : ι → G) :
    ecMul k (∑ i ∈ s, f i) = ∑ i ∈ s, ecMul k (f i) :=
  smul_sum

omit [Fact (Nat.Prime r)] in
theorem nsmul_r_of_ecMul (P : G) (hP : r • P = 0) (k : ZMod r) :
    r • ecMul k P = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm, mul_nsmul, hP, smul_zero]

/-- Prime-order trivial kernel: if `r` is prime, `r • P = 0`, and `P ≠ 0`, then
`ecMul k P = 0 ↔ k = 0`. -/
theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (k : ZMod r) :
    ecMul k P = 0 ↔ k = 0 := by
  constructor
  · intro hk
    by_contra hne
    have hinv : ecMul (k⁻¹ * k) P = ecMul k⁻¹ (ecMul k P) := ecMul_mul P hord k⁻¹ k
    rw [inv_mul_cancel₀ hne, ecMul_one, hk] at hinv
    unfold ecMul at hinv
    rw [smul_zero] at hinv
    exact hP hinv
  · intro hk; rw [hk, ecMul_zero]

/-- Injectivity of `k ↦ ecMul k P` in a prime-order subgroup. -/
theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun k : ZMod r => ecMul k P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-! ### Feldman Verifiable Secret Sharing (VSS) & Multi-Dealer Joint DKG -/

/-- Feldman VSS public commitments `C_k = [a_k]P` for polynomial coefficients `a : Fin t → ZMod r`. -/
def feldmanCommit (P : G) {t : ℕ} (a : Fin t → ZMod r) (k : Fin t) : G :=
  ecMul (a k) P

/-- Feldman VSS verification predicate for share `s_i` at evaluation point `x_i`:
`[s_i]P = ∑_{k=0}^{t-1} [x_i^k] C_k`. -/
def feldmanVerify (P : G) {t : ℕ} (C : Fin t → G) (x_i s_i : ZMod r) : Prop :=
  ecMul s_i P = ∑ k : Fin t, ecMul (x_i ^ (k.1)) (C k)

/-- **Feldman VSS Completeness**: every honest share `s_i = f(x_i)` passes verification. -/
theorem feldman_vss_completeness (P : G) (hord : r • P = 0) {t : ℕ}
    (a : Fin t → ZMod r) (x_i : ZMod r) :
    feldmanVerify P (feldmanCommit P a) x_i (evalCoeffs a x_i) := by
  unfold feldmanVerify feldmanCommit evalCoeffs
  rw [ecMul_sum P hord]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [mul_comm, ecMul_mul P hord]

/-- **Feldman VSS Exact Soundness / Zero-False-Acceptance Cheater Detection**:
in a prime-order group (`r • P = 0`, `P ≠ 0`), a share `s_i` passes Feldman verification
if and only if `s_i = evalCoeffs a x_i`. Any corrupted share (`s_i ≠ evalCoeffs a x_i`)
is detected and rejected with certainty. -/
theorem feldman_vss_verify_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) {t : ℕ}
    (a : Fin t → ZMod r) (x_i s_i : ZMod r) :
    feldmanVerify P (feldmanCommit P a) x_i s_i ↔ s_i = evalCoeffs a x_i := by
  have hhon := feldman_vss_completeness P hord a x_i
  unfold feldmanVerify at hhon ⊢
  rw [← hhon]
  exact ⟨fun h => ecMul_injective P hord hP h, fun h => by rw [h]⟩

theorem feldman_vss_cheater_detected (P : G) (hord : r • P = 0) (hP : P ≠ 0) {t : ℕ}
    (a : Fin t → ZMod r) (x_i s_i : ZMod r) (hcheat : s_i ≠ evalCoeffs a x_i) :
    ¬ feldmanVerify P (feldmanCommit P a) x_i s_i :=
  fun hv => hcheat ((feldman_vss_verify_iff P hord hP a x_i s_i).mp hv)

/-- **Lagrange-in-the-Exponent Public-Key Reconstruction**:
for any qualified subset `S` (`t ≤ |S|`), combining the public share commitments `[s_i]P`
with Lagrange coefficients `λ_{S, i}` reconstructs the public key `C_0 = [a_0]P`. -/
theorem feldman_lagrange_in_exponent_pk (P : G) (hord : r • P = 0) {t : ℕ} (ht : 0 < t)
    (a : Fin t → ZMod r) (S : Finset (ZMod r)) (hcard : t ≤ S.card) :
    ∑ i ∈ S, ecMul (lagrangeCoeffAtZero S i) (ecMul (evalCoeffs a i) P) =
      feldmanCommit P a ⟨0, ht⟩ := by
  have hS : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le ht hcard)
  have hdeg : (polyOfCoeffs a).natDegree < S.card :=
    lt_of_lt_of_le (polyOfCoeffs_natDegree_lt ht a) hcard
  have hrec := lagrange_secret_reconstruction_at_zero S hS (polyOfCoeffs a) hdeg
  simp only [polyOfCoeffs_eval, polyOfCoeffs_eval_zero ht] at hrec
  unfold feldmanCommit
  rw [← hrec, ecMul_sum P hord]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_comm, ecMul_mul P hord]

/-- **Multi-Dealer Joint DKG Aggregation**:
over a set `D` of qualified dealers with polynomials `a d : Fin t → ZMod r`, the pointwise
sum of commitments equals the Feldman commitment of the aggregated secret polynomial,
the aggregated share passes verification against the aggregated commitments, and
Lagrange-in-the-exponent reconstruction recovers the joint group public key `∑_{d ∈ D} C_{d,0}`. -/
def jointCoeffs {ι : Type*} (D : Finset ι) {t : ℕ} (a : ι → Fin t → ZMod r) (k : Fin t) : ZMod r :=
  ∑ d ∈ D, a d k

def jointCommit {ι : Type*} (D : Finset ι) {t : ℕ} (C : ι → Fin t → G) (k : Fin t) : G :=
  ∑ d ∈ D, C d k

def jointShare {ι : Type*} (D : Finset ι) (s : ι → ZMod r → ZMod r) (x : ZMod r) : ZMod r :=
  ∑ d ∈ D, s d x

theorem dkg_joint_commit_eq {ι : Type*} (P : G) (hord : r • P = 0) (D : Finset ι) {t : ℕ}
    (a : ι → Fin t → ZMod r) (k : Fin t) :
    jointCommit D (fun d => feldmanCommit P (a d)) k =
      feldmanCommit P (jointCoeffs D a) k := by
  unfold jointCommit feldmanCommit jointCoeffs
  rw [ecMul_sum P hord]

theorem dkg_joint_share_eq_eval {ι : Type*} (D : Finset ι) {t : ℕ}
    (a : ι → Fin t → ZMod r) (x : ZMod r) :
    jointShare D (fun d => evalCoeffs (a d)) x = evalCoeffs (jointCoeffs D a) x := by
  unfold jointShare evalCoeffs jointCoeffs
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Finset.sum_mul]

theorem dkg_joint_vss_completeness {ι : Type*} (P : G) (hord : r • P = 0) (D : Finset ι) {t : ℕ}
    (a : ι → Fin t → ZMod r) (x_i : ZMod r) :
    feldmanVerify P (jointCommit D (fun d => feldmanCommit P (a d))) x_i
      (jointShare D (fun d => evalCoeffs (a d)) x_i) := by
  have hC : jointCommit D (fun d => feldmanCommit P (a d)) =
      feldmanCommit P (jointCoeffs D a) := funext (dkg_joint_commit_eq P hord D a)
  rw [hC, dkg_joint_share_eq_eval]
  exact feldman_vss_completeness P hord (jointCoeffs D a) x_i

theorem dkg_joint_pk_lagrange {ι : Type*} (P : G) (hord : r • P = 0) (D : Finset ι) {t : ℕ}
    (ht : 0 < t) (a : ι → Fin t → ZMod r) (S : Finset (ZMod r)) (hcard : t ≤ S.card) :
    ∑ i ∈ S, ecMul (lagrangeCoeffAtZero S i)
        (ecMul (jointShare D (fun d => evalCoeffs (a d)) i) P) =
      jointCommit D (fun d => feldmanCommit P (a d)) ⟨0, ht⟩ := by
  rw [dkg_joint_commit_eq P hord D a ⟨0, ht⟩]
  have hsh : ∀ i ∈ S, jointShare D (fun d => evalCoeffs (a d)) i =
      evalCoeffs (jointCoeffs D a) i := fun i _ => dkg_joint_share_eq_eval D a i
  rw [Finset.sum_congr rfl (fun i hi => by rw [hsh i hi])]
  exact feldman_lagrange_in_exponent_pk P hord ht (jointCoeffs D a) S hcard

end PrimeOrderGroup

/-! ## 4. FROST Two-Nonce Threshold Schnorr & Exact Two-Transcript ECDLP Extraction -/

section FROST

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Individual FROST partial signature: `z_i = d_i + ρ_i * e_i + ch * lam_i * s_i`. -/
def frostPartialSig (d_i e_i ρ_i ch lam_i s_i : ZMod r) : ZMod r :=
  d_i + ρ_i * e_i + ch * lam_i * s_i

/-- Individual FROST partial-signature verification equation:
`[z_i]P = D_i + [ρ_i]E_i + [ch * lam_i]Y_i`. -/
def frostPartialVerify (P D_i E_i Y_i : G) (ρ_i ch lam_i z_i : ZMod r) : Prop :=
  ecMul z_i P = D_i + ecMul ρ_i E_i + ecMul (ch * lam_i) Y_i

/-- **FROST Partial-Signature Completeness**: an honest signer's partial signature always
satisfies the individual verification check. -/
theorem frost_partial_sig_completeness (P : G) (hord : r • P = 0)
    (d_i e_i ρ_i ch lam_i s_i : ZMod r) :
    frostPartialVerify P (ecMul d_i P) (ecMul e_i P) (ecMul s_i P) ρ_i ch lam_i
      (frostPartialSig d_i e_i ρ_i ch lam_i s_i) := by
  unfold frostPartialVerify frostPartialSig
  rw [ecMul_add P hord, ecMul_add P hord, ecMul_mul P hord, ecMul_mul P hord]

/-- **FROST Partial-Signature Accountability / Identifiable Abort**:
in a prime-order group (`r • P = 0`, `P ≠ 0`), a signer's partial signature `z_i` verifies
iff `z_i = d_i + ρ_i * e_i + ch * lam_i * s_i`. Any misbehaving signer is uniquely identified
with zero false acceptance. -/
theorem frost_partial_sig_accountability (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (d_i e_i ρ_i ch lam_i s_i z_i : ZMod r) :
    frostPartialVerify P (ecMul d_i P) (ecMul e_i P) (ecMul s_i P) ρ_i ch lam_i z_i ↔
      z_i = frostPartialSig d_i e_i ρ_i ch lam_i s_i := by
  have hhon := frost_partial_sig_completeness P hord d_i e_i ρ_i ch lam_i s_i
  unfold frostPartialVerify at hhon ⊢
  rw [← hhon]
  exact ⟨fun h => ecMul_injective P hord hP h, fun h => by rw [h]⟩

theorem frost_identifiable_abort (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (d_i e_i ρ_i ch lam_i s_i z_i : ZMod r)
    (hbad : z_i ≠ frostPartialSig d_i e_i ρ_i ch lam_i s_i) :
    ¬ frostPartialVerify P (ecMul d_i P) (ecMul e_i P) (ecMul s_i P) ρ_i ch lam_i z_i :=
  fun hv => hbad ((frost_partial_sig_accountability P hord hP d_i e_i ρ_i ch lam_i s_i z_i).mp hv)

/-- **FROST `t`-of-`n` Threshold Schnorr Completeness**:
for any signing coalition `S` with `t ≤ |S|`, secret polynomial `a : Fin t → ZMod r`
with public key `Q = [a_0]P`, two-nonce commitments `R_i = [d_i]P + [ρ_i]([e_i]P)`,
group commitment `R = ∑_{i ∈ S} R_i`, and aggregated signature `z = ∑_{i ∈ S} z_i`,
the standard single-key Schnorr verification equation `[z]P = R + [ch]Q` holds identically. -/
theorem frost_threshold_completeness (P : G) (hord : r • P = 0) {t : ℕ} (ht : 0 < t)
    (a : Fin t → ZMod r) (S : Finset (ZMod r)) (hcard : t ≤ S.card)
    (d e ρ : ZMod r → ZMod r) (ch : ZMod r) :
    let R : G := ∑ i ∈ S, (ecMul (d i) P + ecMul (ρ i) (ecMul (e i) P))
    let Q : G := ecMul (a ⟨0, ht⟩) P
    let z : ZMod r :=
      ∑ i ∈ S, frostPartialSig (d i) (e i) (ρ i) ch (lagrangeCoeffAtZero S i) (evalCoeffs a i)
    ecMul z P = R + ecMul ch Q := by
  intro R Q z
  have hS : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le ht hcard)
  have hdeg : (polyOfCoeffs a).natDegree < S.card :=
    lt_of_lt_of_le (polyOfCoeffs_natDegree_lt ht a) hcard
  have hrec := lagrange_secret_reconstruction_at_zero S hS (polyOfCoeffs a) hdeg
  simp only [polyOfCoeffs_eval, polyOfCoeffs_eval_zero ht] at hrec
  have hz_eq : z = (∑ i ∈ S, (d i + ρ i * e i)) + ch * a ⟨0, ht⟩ := by
    unfold z frostPartialSig
    rw [Finset.sum_add_distrib]
    congr 1
    calc ∑ i ∈ S, ch * lagrangeCoeffAtZero S i * evalCoeffs a i
        = ∑ i ∈ S, ch * (evalCoeffs a i * lagrangeCoeffAtZero S i) := by
            refine Finset.sum_congr rfl ?_
            intro i _; ring
      _ = ch * ∑ i ∈ S, evalCoeffs a i * lagrangeCoeffAtZero S i := by
            rw [← Finset.mul_sum]
      _ = ch * a ⟨0, ht⟩ := by rw [hrec]
  rw [hz_eq, ecMul_add P hord, ecMul_sum P hord, ecMul_mul P hord]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [ecMul_add P hord, ecMul_mul P hord]

/-- **Exact Two-Transcript Special-Soundness ECDLP Extraction (with Prime-Order Subgroup Check)**:
given ANY group point `Q : G` passing the prime-order subgroup check `hQ : r • Q = 0`,
any commitment `R : G`, and two accepting FROST / Schnorr transcripts `(R, ch1, z1)` and
`(R, ch2, z2)` with `ch1 ≠ ch2`, the extractor deterministically recovers the discrete
logarithm `x_rec = (z1 - z2) / (ch1 - ch2)` satisfying `[x_rec]P = Q`.

Note: `hQ : r • Q = 0` is mathematically indispensable — inverting `(ch1 - ch2)` in `ZMod r`
on `Q` requires `ecMul_mul Q hQ`, which fails on small-subgroup cofactor points. -/
theorem frost_two_transcript_ecdlp_extract (P Q R : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0)
    (ch1 ch2 z1 z2 : ZMod r) (hne : ch1 ≠ ch2)
    (h1 : ecMul z1 P = R + ecMul ch1 Q)
    (h2 : ecMul z2 P = R + ecMul ch2 Q) :
    ecMul ((z1 - z2) / (ch1 - ch2)) P = Q := by
  have hdiff_ne : ch1 - ch2 ≠ 0 := sub_ne_zero.mpr hne
  have hsub : ecMul (z1 - z2) P = ecMul (ch1 - ch2) Q := by
    rw [ecMul_sub P hordP, ecMul_sub Q hordQ, h1, h2]
    abel
  have hinv := congrArg (fun X : G => ecMul ((ch1 - ch2)⁻¹) X) hsub
  rw [← ecMul_mul P hordP, ← ecMul_mul Q hordQ, inv_mul_cancel₀ hdiff_ne, ecMul_one] at hinv
  rw [div_eq_inv_mul]
  exact hinv

/-- If `Q = [x]P` in a prime-order group (`r • P = 0`, `P ≠ 0`), then the two-transcript
FROST extractor recovers the exact secret scalar `x`. -/
theorem frost_two_transcript_extract_eq_secret (P R : G)
    (hordP : r • P = 0) (hP : P ≠ 0)
    (x ch1 ch2 z1 z2 : ZMod r) (hne : ch1 ≠ ch2)
    (h1 : ecMul z1 P = R + ecMul ch1 (ecMul x P))
    (h2 : ecMul z2 P = R + ecMul ch2 (ecMul x P)) :
    (z1 - z2) / (ch1 - ch2) = x := by
  have hordQ : r • ecMul x P = 0 := nsmul_r_of_ecMul P hordP x
  have hext := frost_two_transcript_ecdlp_extract P (ecMul x P) R hordP hordQ ch1 ch2 z1 z2 hne h1 h2
  exact ecMul_injective P hordP hP hext

end FROST

end ShamirFeldmanFROST
