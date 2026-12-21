import Mathlib

/-!
# Artin–Rees Lemma (1956) and Krull's Intersection Theorem (1938)

A 100%-from-scratch formalization in Lean 4 + Mathlib (zero `sorry`, zero custom axioms) of:
1. **Rees Algebra (`reesSubalgebra I`)** of an ideal `I` in a commutative ring `R`, defined as the
   `R`-subalgebra of `Polynomial R` of polynomials whose degree-`n` coefficient lies in `I ^ n`.
2. **Finite Type & Noetherianity of the Rees Algebra (`reesSubalgebra_finiteType`,
   `isNoetherianRing_reesSubalgebra`)**: when `R` is Noetherian, `reesSubalgebra I` is generated
   as an `R`-algebra by finitely many degree-1 monomials `a X` (`a ∈ s`), hence is Noetherian via
   Hilbert's Basis Theorem.
3. **Tensor-Product Rees Module (`reesTopMod I M` & `reesFilteredSubmod I N`)** inside
   `Polynomial R ⊗[R] M` with explicit degree-`n` coefficient extraction
   `coeffM n : (Polynomial R ⊗[R] M) →ₗ[R] M` and finite generation of `reesTopMod I M` over
   `reesSubalgebra I` when `M` is finitely generated.
4. **The Artin–Rees Lemma (1956) (`artin_rees_lemma`, `artin_rees_ideals`)**: for a Noetherian
   commutative ring `R`, an ideal `I`, a finitely generated `R`-module `M`, and a submodule `N ≤ M`,
   there exists `k : ℕ` such that for all `n ≥ k`,
     `(I ^ n • ⊤) ⊓ N = I ^ (n - k) • ((I ^ k • ⊤) ⊓ N)`.
5. **Krull's Intersection Theorem (1938)**:
   - General submodule form (`krull_intersection_smul_eq`, `krull_intersection_submodule`):
     for `K = ⨅ n, I ^ n • ⊤`, `I • K = K` and `∃ a ∈ I, ∀ x ∈ K, (1 - a) • x = 0`.
   - Noetherian domain form (`krull_intersection_domain`): for every proper ideal `I ≠ ⊤` in a
     Noetherian integral domain `R`, `⨅ n : ℕ, I ^ n = ⊥`.
   - Jacobson radical & local ring forms (`krull_intersection_jacobson`, `krull_intersection_local`,
     `krull_intersection_local_ideal`): for `I ≤ Ring.jacobson R` (e.g., any proper ideal of a
     Noetherian local ring), `⨅ n : ℕ, I ^ n • (⊤ : Submodule R M) = ⊥` and `⨅ n : ℕ, I ^ n = ⊥`.
   - `I`-adic separation of submodules (`krull_adic_separation`): for `I ≤ Ring.jacobson R` and
     every submodule `N ≤ M`, `⨅ n : ℕ, (N ⊔ I ^ n • ⊤) = N`.
-/

noncomputable section

open scoped BigOperators Pointwise TensorProduct

namespace ArtinReesKrull

/-! ## Section 1: The Rees Algebra `R[It] ⊆ R[X]` and its Noetherianity -/

section ReesAlgebra

variable {R : Type*} [CommRing R]

/-- Membership predicate for the Rees algebra `R[It] ⊆ R[X]`: every degree-`n` coefficient lies
    in `I ^ n`. -/
def inReesRing (I : Ideal R) (p : Polynomial R) : Prop :=
  ∀ n : ℕ, p.coeff n ∈ I ^ n

/-- Elementary range-sum expansion of polynomial product coefficients (independent of antidiagonal
    API). -/
lemma coeff_mul_eq_sum_range (q p : Polynomial R) (n : ℕ) :
    (q * p).coeff n = ∑ k ∈ Finset.range (n + 1), q.coeff k * p.coeff (n - k) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [add_mul, Polynomial.coeff_add, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_add, add_mul]
  | monomial d a =>
    conv_lhs =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul']
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (Polynomial.monomial d a).coeff k * p.coeff (n - k) =
        if k = d then a * p.coeff (n - d) else 0 := fun k _ => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases h : d = k
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases h : d ≤ n
    · simp [h, Finset.mem_range, Nat.lt_succ_of_le h]
    · have hnot : ¬ d < n + 1 := by omega
      simp [h, Finset.mem_range, hnot]

/-- The **Rees subalgebra** `R[It]` of `Polynomial R` associated to an ideal `I ≤ R`. -/
def reesSubalgebra (I : Ideal R) : Subalgebra R (Polynomial R) where
  carrier := {p | inReesRing I p}
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul_eq_sum_range]
    refine Submodule.sum_mem (I ^ n) fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmul : p.coeff k * q.coeff (n - k) ∈ I ^ k * I ^ (n - k) :=
      Ideal.mul_mem_mul (hp k) (hq (n - k))
    rwa [← pow_add, Nat.add_sub_of_le hle] at hmul
  one_mem' := by
    intro n
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h; simp
    · exact zero_mem _
  add_mem' := by
    intro p q hp hq n
    rw [Polynomial.coeff_add]
    exact add_mem (hp n) (hq n)
  zero_mem' := by
    intro n
    rw [Polynomial.coeff_zero]
    exact zero_mem _
  algebraMap_mem' := by
    intro r n
    change (Polynomial.C r).coeff n ∈ I ^ n
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · exact zero_mem _

@[simp]
lemma mem_reesSubalgebra (I : Ideal R) (p : Polynomial R) :
    p ∈ reesSubalgebra I ↔ ∀ n : ℕ, p.coeff n ∈ I ^ n := Iff.rfl

/-- A monomial `a X^n` with `a ∈ I^n` lies in `reesSubalgebra I`. -/
lemma monomial_mem_reesSubalgebra {I : Ideal R} {n : ℕ} {a : R} (ha : a ∈ I ^ n) :
    Polynomial.monomial n a ∈ reesSubalgebra I := by
  intro m
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact ha
  · exact zero_mem _

/-- Every degree-1 monomial `a X` (`a ∈ I`) lies in `reesSubalgebra I`. -/
lemma monomial_one_mem_reesSubalgebra {I : Ideal R} {a : R} (ha : a ∈ I) :
    Polynomial.monomial 1 a ∈ reesSubalgebra I :=
  monomial_mem_reesSubalgebra (by simpa using ha)

/-- For any finite generating set `s : Finset R` of `I`, the degree-1 monomials `a X` (`a ∈ s`)
    generate `reesSubalgebra I` as an `R`-algebra. -/
theorem reesSubalgebra_adjoin_eq_top (I : Ideal R) (s : Finset R)
    (hs : Ideal.span (s : Set R) = I) :
    Algebra.adjoin R
      {p : reesSubalgebra I | ∃ a ∈ s, p.1 = Polynomial.monomial 1 a} = ⊤ := by
  set T : Set (reesSubalgebra I) :=
    {p : reesSubalgebra I | ∃ a ∈ s, p.1 = Polynomial.monomial 1 a}
  have hmem_mon : ∀ (n : ℕ) (a : R), a ∈ I ^ n →
      ∃ ha : Polynomial.monomial n a ∈ reesSubalgebra I,
        (⟨Polynomial.monomial n a, ha⟩ : reesSubalgebra I) ∈ Algebra.adjoin R T := by
    intro n
    induction n with
    | zero =>
      intro a ha
      refine ⟨monomial_mem_reesSubalgebra ha, ?_⟩
      have heq : (⟨Polynomial.monomial 0 a, monomial_mem_reesSubalgebra ha⟩ : reesSubalgebra I) =
          algebraMap R (reesSubalgebra I) a := by
        apply Subtype.ext
        change Polynomial.monomial 0 a = Polynomial.C a
        simp [Polynomial.monomial_zero_left]
      rw [heq]
      exact Subalgebra.algebraMap_mem _ a
    | succ n ih =>
      intro a ha
      rw [pow_succ'] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro r hr b hb
        have hr' : r ∈ Ideal.span (s : Set R) := hs.symm ▸ hr
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr'
        · intro x hx
          have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
          have hx1 : (⟨Polynomial.monomial 1 x, monomial_one_mem_reesSubalgebra hxI⟩ :
              reesSubalgebra I) ∈ Algebra.adjoin R T :=
            Algebra.subset_adjoin ⟨x, hx, rfl⟩
          obtain ⟨hbm, hbn⟩ := ih b hb
          have hmul := mul_mem hx1 hbn
          refine ⟨monomial_mem_reesSubalgebra (by rw [pow_succ']; exact Ideal.mul_mem_mul hxI hb), ?_⟩
          convert hmul using 1
          apply Subtype.ext
          change Polynomial.monomial (n + 1) (x * b) =
            Polynomial.monomial 1 x * Polynomial.monomial n b
          rw [Polynomial.monomial_mul_monomial, Nat.add_comm]
        · refine ⟨by simp, ?_⟩
          convert zero_mem (Algebra.adjoin R T) using 1
          apply Subtype.ext; simp
        · intro x y _ _ ⟨hx_m, hx'⟩ ⟨hy_m, hy'⟩
          have hsum := add_mem hx' hy'
          refine ⟨by rw [add_mul, map_add]; exact add_mem hx_m hy_m, ?_⟩
          convert hsum using 1
          apply Subtype.ext
          change Polynomial.monomial (n + 1) ((x + y) * b) =
            Polynomial.monomial (n + 1) (x * b) + Polynomial.monomial (n + 1) (y * b)
          rw [add_mul, map_add]
        · intro c x _ ⟨hx_m, hx'⟩
          have hsmul := Subalgebra.smul_mem (Algebra.adjoin R T) hx' c
          have hmon_eq : Polynomial.monomial (n + 1) ((c * x) * b) =
              c • Polynomial.monomial (n + 1) (x * b) := by
            rw [mul_assoc, Polynomial.smul_monomial, smul_eq_mul]
          refine ⟨by rw [smul_eq_mul, hmon_eq]; exact Subalgebra.smul_mem _ hx_m c, ?_⟩
          convert hsmul using 1
          apply Subtype.ext
          change Polynomial.monomial (n + 1) ((c • x) * b) = c • Polynomial.monomial (n + 1) (x * b)
          rw [smul_eq_mul]
          exact hmon_eq
      · intro x y ⟨hx_m, hx⟩ ⟨hy_m, hy⟩
        have hsum := add_mem hx hy
        refine ⟨by rw [map_add]; exact add_mem hx_m hy_m, ?_⟩
        convert hsum using 1
        apply Subtype.ext
        change Polynomial.monomial (n + 1) (x + y) =
          Polynomial.monomial (n + 1) x + Polynomial.monomial (n + 1) y
        rw [map_add]
  rw [eq_top_iff]
  rintro ⟨p, hp⟩ _
  have hsum_eq : (⟨p, hp⟩ : reesSubalgebra I) =
      ∑ i ∈ p.support, (⟨Polynomial.monomial i (p.coeff i), monomial_mem_reesSubalgebra (hp i)⟩ :
        reesSubalgebra I) := by
    apply Subtype.ext
    change (reesSubalgebra I).val ⟨p, hp⟩ = (reesSubalgebra I).val _
    rw [map_sum]
    exact Polynomial.as_sum_support p
  rw [hsum_eq]
  refine sum_mem fun i _ => ?_
  obtain ⟨_, hi⟩ := hmem_mon i (p.coeff i) (hp i)
  exact hi

/-- **Finite Type of the Rees Algebra**: if `I` is finitely generated, then `reesSubalgebra I` is
    a finite-type `R`-algebra. -/
theorem reesSubalgebra_finiteType {I : Ideal R} (hI : I.FG) :
    Algebra.FiniteType R (reesSubalgebra I) := by
  classical
  obtain ⟨s, hs⟩ := hI
  let Tfin : Finset (reesSubalgebra I) :=
    s.attach.image fun a =>
      ⟨Polynomial.monomial 1 a.1, monomial_one_mem_reesSubalgebra (hs ▸ Ideal.subset_span a.2)⟩
  have hTcoe : (Tfin : Set (reesSubalgebra I)) =
      {p : reesSubalgebra I | ∃ a ∈ s, p.1 = Polynomial.monomial 1 a} := by
    ext ⟨p, hp⟩
    simp only [Tfin, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists, Set.mem_ofPred_eq, Subtype.mk.injEq]
    constructor
    · rintro ⟨a, ha, hpa⟩; exact ⟨a, ha, hpa.symm⟩
    · rintro ⟨a, ha, hpa⟩; exact ⟨a, ha, hpa.symm⟩
  refine ⟨⟨Tfin, ?_⟩⟩
  rw [hTcoe]
  exact reesSubalgebra_adjoin_eq_top I s hs

/-- **Noetherianity of the Rees Algebra**: for any ideal `I` in a Noetherian ring `R`, the Rees
    algebra `R[It]` is a Noetherian ring (via Hilbert's Basis Theorem). -/
theorem isNoetherianRing_reesSubalgebra [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (reesSubalgebra I) := by
  have : Algebra.FiniteType R (reesSubalgebra I) :=
    reesSubalgebra_finiteType (IsNoetherian.noetherian I)
  exact Algebra.FiniteType.isNoetherianRing R (reesSubalgebra I)

end ReesAlgebra

/-! ## Section 2: The Tensor-Product Rees Module inside `Polynomial R ⊗[R] M` -/

section ReesModule

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

private lemma smul_mono_right {I : Ideal R} {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    I • N₁ ≤ I • N₂ :=
  Submodule.smul_le.mpr fun _ hr _ hx => Submodule.smul_mem_smul hr (h hx)

/-- The degree-`n` coefficient extraction map `Polynomial R ⊗[R] M →ₗ[R] M`, sending
    `p ⊗ₜ m ↦ p.coeff n • m`. -/
def coeffM (n : ℕ) : (Polynomial R ⊗[R] M) →ₗ[R] M :=
  TensorProduct.lift
    { toFun := fun p =>
        { toFun := fun m => p.coeff n • m
          map_add' := fun m₁ m₂ => smul_add _ _ _
          map_smul' := fun r m => by
            dsimp only [RingHom.id_apply]
            rw [← mul_smul, mul_comm, mul_smul] }
      map_add' := fun p q => by
        ext m; change (p + q).coeff n • m = p.coeff n • m + q.coeff n • m
        rw [Polynomial.coeff_add, add_smul]
      map_smul' := fun r p => by
        ext m; change (r • p).coeff n • m = r • (p.coeff n • m)
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, mul_smul] }

@[simp]
lemma coeffM_tmul (n : ℕ) (p : Polynomial R) (m : M) :
    coeffM n (p ⊗ₜ[R] m) = p.coeff n • m := rfl

/-- Convolution formula for `coeffM n` under scalar multiplication by `q : Polynomial R`. -/
lemma coeffM_poly_smul (n : ℕ) (q : Polynomial R) (z : Polynomial R ⊗[R] M) :
    coeffM n (q • z) = ∑ k ∈ Finset.range (n + 1), q.coeff k • coeffM (n - k) z := by
  induction z using TensorProduct.inductionOn with
  | tmul p m =>
    change coeffM n ((q * p) ⊗ₜ[R] m) = _
    rw [coeffM_tmul, coeff_mul_eq_sum_range, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeffM_tmul, mul_smul]
  | add z₁ z₂ hz₁ hz₂ =>
    rw [smul_add, map_add, hz₁, hz₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, smul_add]

/-- Every element `z : Polynomial R ⊗[R] M` has finite degree support and reconstructs from its
    coefficients `coeffM d z`. -/
lemma exists_degree_bound (z : Polynomial R ⊗[R] M) :
    ∃ D : ℕ, (∀ d ≥ D, coeffM d z = 0) ∧
      z = ∑ d ∈ Finset.range D, (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z := by
  induction z using TensorProduct.inductionOn with
  | tmul p m =>
    refine ⟨p.natDegree + 1, ?_, ?_⟩
    · intro d hd
      rw [coeffM_tmul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
    · have hp : p = ∑ d ∈ Finset.range (p.natDegree + 1), Polynomial.monomial d (p.coeff d) := by
        simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range p
      conv_lhs => rw [hp]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [coeffM_tmul, ← TensorProduct.smul_tmul, Polynomial.smul_monomial, smul_eq_mul, mul_one]
  | add z₁ z₂ hz₁_ex hz₂_ex =>
    obtain ⟨D₁, hD₁, hz₁⟩ := hz₁_ex
    obtain ⟨D₂, hD₂, hz₂⟩ := hz₂_ex
    refine ⟨max D₁ D₂, ?_, ?_⟩
    · intro d hd
      rw [map_add, hD₁ d (le_trans (le_max_left _ _) hd), hD₂ d (le_trans (le_max_right _ _) hd),
        add_zero]
    · have hs₁ : ∑ d ∈ Finset.range (max D₁ D₂),
          (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z₁ =
          ∑ d ∈ Finset.range D₁, (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z₁ := by
        symm
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun d _ hd => ?_
        have hge : d ≥ D₁ := by rw [Finset.mem_range] at hd; omega
        rw [hD₁ d hge, TensorProduct.tmul_zero]
      have hs₂ : ∑ d ∈ Finset.range (max D₁ D₂),
          (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z₂ =
          ∑ d ∈ Finset.range D₂, (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z₂ := by
        symm
        refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun d _ hd => ?_
        have hge : d ≥ D₂ := by rw [Finset.mem_range] at hd; omega
        rw [hD₂ d hge, TensorProduct.tmul_zero]
      calc z₁ + z₂
          = (∑ d ∈ Finset.range D₁, (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z₁) +
            (∑ d ∈ Finset.range D₂, (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z₂) := by
              rw [← hz₁, ← hz₂]
        _ = (∑ d ∈ Finset.range (max D₁ D₂), (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z₁) +
            (∑ d ∈ Finset.range (max D₁ D₂), (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d z₂) := by
              rw [hs₁, hs₂]
        _ = ∑ d ∈ Finset.range (max D₁ D₂),
              (Polynomial.monomial d (1 : R)) ⊗ₜ[R] coeffM d (z₁ + z₂) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [map_add, TensorProduct.tmul_add]

/-- Action of `reesSubalgebra I` on `Polynomial R ⊗[R] M` induced by inclusion into `Polynomial R`. -/
local instance reesAction (I : Ideal R) : Module (reesSubalgebra I) (Polynomial R ⊗[R] M) :=
  Module.compHom (Polynomial R ⊗[R] M) (reesSubalgebra I).val.toRingHom

lemma coeffM_rees_smul (I : Ideal R) (n : ℕ) (q : reesSubalgebra I) (z : Polynomial R ⊗[R] M) :
    coeffM n (q • z) = ∑ k ∈ Finset.range (n + 1), q.1.coeff k • coeffM (n - k) z :=
  coeffM_poly_smul n q.1 z

/-- The **Rees module** `R[It] ⊗ M` restricted to degree-`n` coefficients in `I ^ n • ⊤`. -/
def reesTopMod (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule (reesSubalgebra I) (Polynomial R ⊗[R] M) where
  carrier := {z | ∀ n : ℕ, coeffM n z ∈ I ^ n • (⊤ : Submodule R M)}
  add_mem' := fun hz₁ hz₂ n => by rw [map_add]; exact add_mem (hz₁ n) (hz₂ n)
  zero_mem' := fun n => by rw [map_zero]; exact zero_mem _
  smul_mem' := by
    intro q z hz n
    change coeffM n (q.1 • z) ∈ I ^ n • (⊤ : Submodule R M)
    rw [coeffM_poly_smul]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : q.1.coeff k ∈ I ^ k := q.2 k
    have h2 : coeffM (n - k) z ∈ I ^ (n - k) • (⊤ : Submodule R M) := hz (n - k)
    have hmem : q.1.coeff k • coeffM (n - k) z ∈ I ^ k • (I ^ (n - k) • (⊤ : Submodule R M)) :=
      Submodule.smul_mem_smul h1 h2
    rwa [← mul_smul, ← pow_add, Nat.add_sub_of_le hle] at hmem

/-- The **filtered Rees submodule** of a submodule `N ≤ M`: elements `z ∈ reesTopMod I M` whose
    coefficients all lie in `N`, i.e., `coeffM n z ∈ (I ^ n • ⊤) ⊓ N` for all `n`. -/
def reesFilteredSubmod (I : Ideal R) (N : Submodule R M) :
    Submodule (reesSubalgebra I) (reesTopMod I M) where
  carrier := {z | ∀ n : ℕ, coeffM n z.1 ∈ N}
  add_mem' := fun {z₁ z₂} hz₁ hz₂ n => by
    change coeffM n (z₁.1 + z₂.1) ∈ N
    rw [map_add]; exact add_mem (hz₁ n) (hz₂ n)
  zero_mem' := fun n => by
    change coeffM n 0 ∈ N
    rw [map_zero]; exact zero_mem _
  smul_mem' := by
    intro q z hz n
    change coeffM n (q • z.1) ∈ N
    rw [coeffM_rees_smul]
    exact Submodule.sum_mem N fun k _ => N.smul_mem (q.1.coeff k) (hz (n - k))

/-- If `M` is finitely generated over `R`, then `reesTopMod I M` is finitely generated over
    `reesSubalgebra I` (generated by `1 ⊗ₜ g` for a finite `R`-generating set of `M`). -/
theorem reesTopMod_fg (I : Ideal R) [Module.Finite R M] :
    Module.Finite (reesSubalgebra I) (reesTopMod I M) := by
  classical
  have hfg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
  obtain ⟨s, hs⟩ := hfg
  have hmem_one : ∀ m : M, (1 : Polynomial R) ⊗ₜ[R] m ∈ reesTopMod I M := by
    intro m n
    rw [coeffM_tmul, Polynomial.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  let gens : Finset (Polynomial R ⊗[R] M) := s.image fun m => (1 : Polynomial R) ⊗ₜ[R] m
  refine Module.Finite.iff_fg.mpr ⟨gens, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro z hz
    simp only [gens, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
    obtain ⟨m, _, rfl⟩ := hz
    exact hmem_one m
  · intro z hz
    have hmon_smul : ∀ (d : ℕ) (a : R) (_ : a ∈ I ^ d) (m : M),
        (Polynomial.monomial d (1 : R)) ⊗ₜ[R] (a • m) ∈
          Submodule.span (reesSubalgebra I) (gens : Set (Polynomial R ⊗[R] M)) := by
      intro d a ha m
      have hm : m ∈ Submodule.span R (s : Set M) := by rw [hs]; exact Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · intro g hg
        let q : reesSubalgebra I := ⟨Polynomial.monomial d a, monomial_mem_reesSubalgebra ha⟩
        have hu : (1 : Polynomial R) ⊗ₜ[R] g ∈
            Submodule.span (reesSubalgebra I) (gens : Set (Polynomial R ⊗[R] M)) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, hg, rfl⟩))
        have hqu := Submodule.smul_mem _ q hu
        convert hqu using 1
        change (Polynomial.monomial d (1 : R)) ⊗ₜ[R] (a • g) =
          (Polynomial.monomial d a * (1 : Polynomial R)) ⊗ₜ[R] g
        rw [mul_one, ← TensorProduct.smul_tmul, Polynomial.smul_monomial, smul_eq_mul, mul_one]
      · simp
      · intro x y _ _ hx hy
        rw [smul_add, TensorProduct.tmul_add]
        exact add_mem hx hy
      · intro r x _ hx
        let q : reesSubalgebra I := ⟨Polynomial.C r, (reesSubalgebra I).algebraMap_mem r⟩
        have hqx := Submodule.smul_mem _ q hx
        convert hqx using 1
        change (Polynomial.monomial d (1 : R)) ⊗ₜ[R] (a • (r • x)) =
          (Polynomial.C r * Polynomial.monomial d (1 : R)) ⊗ₜ[R] (a • x)
        rw [Polynomial.C_mul_monomial, mul_one,
          show Polynomial.monomial d r = r • Polynomial.monomial d (1 : R) by
            rw [Polynomial.smul_monomial, smul_eq_mul, mul_one],
          TensorProduct.smul_tmul, smul_comm]
    have hmon_mem : ∀ (d : ℕ) (x : M), x ∈ I ^ d • (⊤ : Submodule R M) →
        (Polynomial.monomial d (1 : R)) ⊗ₜ[R] x ∈
          Submodule.span (reesSubalgebra I) (gens : Set (Polynomial R ⊗[R] M)) := by
      intro d x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha m _
        exact hmon_smul d a ha m
      · intro x₁ x₂ hx₁ hx₂
        rw [TensorProduct.tmul_add]
        exact add_mem hx₁ hx₂
    obtain ⟨D, _, hDeq⟩ := exists_degree_bound z
    rw [hDeq]
    exact Submodule.sum_mem _ fun d _ => hmon_mem d (coeffM d z) (hz d)

/-! ## Section 3: The Artin–Rees Lemma (1956) -/

/-- **The Artin–Rees Lemma (1956) (100% from scratch)**:
    Let `R` be a Noetherian commutative ring, `I` an ideal of `R`, `M` a finitely generated
    `R`-module, and `N ≤ M` a submodule. Then there exists `k : ℕ` such that for all `n ≥ k`,
      `(I ^ n • ⊤) ⊓ N = I ^ (n - k) • ((I ^ k • ⊤) ⊓ N)`. -/
theorem artin_rees_lemma [IsNoetherianRing R] (I : Ideal R) [Module.Finite R M]
    (N : Submodule R M) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n →
      (I ^ n • (⊤ : Submodule R M)) ⊓ N =
        I ^ (n - k) • ((I ^ k • (⊤ : Submodule R M)) ⊓ N) := by
  have : IsNoetherianRing (reesSubalgebra I) := isNoetherianRing_reesSubalgebra I
  have : Module.Finite (reesSubalgebra I) (reesTopMod I M) := reesTopMod_fg I
  have : IsNoetherian (reesSubalgebra I) (reesTopMod I M) :=
    isNoetherian_of_isNoetherianRing_of_finite (reesSubalgebra I) (reesTopMod I M)
  have hfg : (reesFilteredSubmod I N).FG := IsNoetherian.noetherian (reesFilteredSubmod I N)
  obtain ⟨S, hS⟩ := hfg
  choose degOf hdeg_zero _ using fun u : reesTopMod I M => exists_degree_bound u.1
  let k : ℕ := S.sup degOf
  refine ⟨k, fun n hkn => le_antisymm ?_ ?_⟩
  · intro x ⟨hxI, hxN⟩
    let zTop : reesTopMod I M :=
      ⟨(Polynomial.monomial n (1 : R)) ⊗ₜ[R] x, by
        intro m
        rw [coeffM_tmul, Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with h
        · subst h; rw [one_smul]; exact hxI
        · simp⟩
    have hzF : zTop ∈ reesFilteredSubmod I N := by
      intro m
      change coeffM m ((Polynomial.monomial n (1 : R)) ⊗ₜ[R] x) ∈ N
      rw [coeffM_tmul, Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h
      · subst h; rw [one_smul]; exact hxN
      · simp
    rw [← hS, Submodule.mem_span_finset] at hzF
    obtain ⟨f, _, hf_sum⟩ := hzF
    have hcoeff : coeffM n zTop.1 =
        ∑ u ∈ S, ∑ p ∈ Finset.range (n + 1), (f u).1.coeff p • coeffM (n - p) u.1 := by
      have h1 : zTop.1 = ∑ u ∈ S, (f u) • u.1 := by
        have := congrArg (reesTopMod I M).subtype hf_sum
        rw [map_sum] at this
        exact this.symm
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun u _ => coeffM_rees_smul I n (f u) u.1
    have hlhs : coeffM n zTop.1 = x := by
      change coeffM n ((Polynomial.monomial n (1 : R)) ⊗ₜ[R] x) = x
      simp [coeffM_tmul]
    rw [hlhs] at hcoeff
    rw [hcoeff]
    refine Submodule.sum_mem _ fun u huS => Submodule.sum_mem _ fun p hp => ?_
    have hple : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hpk : k ≤ n - p
    · have hdeg_le : degOf u ≤ k := Finset.le_sup (f := degOf) huS
      rw [hdeg_zero u (n - p) (le_trans hdeg_le hpk), smul_zero]
      exact zero_mem _
    · have hplt : n - p < k := Nat.lt_of_not_ge hpk
      have hsplit : p = (n - k) + (k - (n - p)) := by omega
      have hcoeff_mem : (f u).1.coeff p ∈ I ^ (n - k) * I ^ (k - (n - p)) := by
        rw [← pow_add, ← hsplit]
        exact (f u).2 p
      have huF : u ∈ reesFilteredSubmod I N := by
        rw [← hS]; exact Submodule.subset_span huS
      have hu_mem : coeffM (n - p) u.1 ∈ (I ^ (n - p) • (⊤ : Submodule R M)) ⊓ N :=
        ⟨u.2 (n - p), huF (n - p)⟩
      have hstep : I ^ (k - (n - p)) • ((I ^ (n - p) • (⊤ : Submodule R M)) ⊓ N) ≤
          (I ^ k • (⊤ : Submodule R M)) ⊓ N := by
        refine le_inf ?_ ?_
        · calc I ^ (k - (n - p)) • ((I ^ (n - p) • (⊤ : Submodule R M)) ⊓ N)
              ≤ I ^ (k - (n - p)) • (I ^ (n - p) • (⊤ : Submodule R M)) :=
                smul_mono_right inf_le_left
            _ = (I ^ (k - (n - p)) * I ^ (n - p)) • (⊤ : Submodule R M) := (mul_smul _ _ _).symm
            _ = I ^ k • (⊤ : Submodule R M) := by
                rw [← pow_add, Nat.sub_add_cancel (le_of_lt hplt)]
        · calc I ^ (k - (n - p)) • ((I ^ (n - p) • (⊤ : Submodule R M)) ⊓ N)
              ≤ I ^ (k - (n - p)) • N := smul_mono_right inf_le_right
            _ ≤ N := Submodule.smul_le_right
      have htotal : (f u).1.coeff p • coeffM (n - p) u.1 ∈
          (I ^ (n - k) * I ^ (k - (n - p))) • ((I ^ (n - p) • (⊤ : Submodule R M)) ⊓ N) :=
        Submodule.smul_mem_smul hcoeff_mem hu_mem
      rw [mul_smul] at htotal
      exact smul_mono_right hstep htotal
  · refine le_inf ?_ ?_
    · calc I ^ (n - k) • ((I ^ k • (⊤ : Submodule R M)) ⊓ N)
          ≤ I ^ (n - k) • (I ^ k • (⊤ : Submodule R M)) := smul_mono_right inf_le_left
        _ = (I ^ (n - k) * I ^ k) • (⊤ : Submodule R M) := (mul_smul _ _ _).symm
        _ = I ^ n • (⊤ : Submodule R M) := by rw [← pow_add, Nat.sub_add_cancel hkn]
    · calc I ^ (n - k) • ((I ^ k • (⊤ : Submodule R M)) ⊓ N)
          ≤ I ^ (n - k) • N := smul_mono_right inf_le_right
        _ ≤ N := Submodule.smul_le_right

/-- **Artin–Rees Lemma for Ideals**: for ideals `I, J` in a Noetherian ring `R`, there exists
    `k : ℕ` such that for all `n ≥ k`, `I ^ n ⊓ J = I ^ (n - k) * (I ^ k ⊓ J)`. -/
theorem artin_rees_ideals [IsNoetherianRing R] (I J : Ideal R) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → I ^ n ⊓ J = I ^ (n - k) * (I ^ k ⊓ J) := by
  obtain ⟨k, hk⟩ := artin_rees_lemma (M := R) I J
  refine ⟨k, fun n hkn => ?_⟩
  have h := hk n hkn
  simpa [smul_eq_mul, Ideal.mul_top] using h

end ReesModule

/-! ## Section 4: Krull's Intersection Theorem (1938) & `I`-adic Separation -/

section KrullIntersection

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Artin–Rees Fixed-Point Step**: for any ideal `I` in a Noetherian ring `R` and finitely
    generated `R`-module `M`, the `I`-adic intersection `K := ⨅ n : ℕ, I ^ n • ⊤` satisfies
    `I • K = K`. -/
theorem krull_intersection_smul_eq [IsNoetherianRing R] (I : Ideal R) [Module.Finite R M] :
    I • (⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)) = ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M) := by
  set K : Submodule R M := ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)
  refine le_antisymm Submodule.smul_le_right ?_
  obtain ⟨k, hk⟩ := artin_rees_lemma (M := M) I K
  have hstep := hk (k + 1) (Nat.le_succ k)
  have hsub : K ≤ (I ^ (k + 1) • (⊤ : Submodule R M)) ⊓ K :=
    le_inf (iInf_le (fun n => I ^ n • (⊤ : Submodule R M)) (k + 1)) le_rfl
  rw [hstep, Nat.add_sub_cancel_left, pow_one] at hsub
  exact le_trans hsub (smul_mono_right inf_le_right)

/-- **Krull's Intersection Theorem — General Submodule Form (1938)**:
    Let `R` be a Noetherian ring, `I` an ideal of `R`, and `M` a finitely generated `R`-module.
    Then there exists `a ∈ I` such that `(1 - a) • x = 0` for EVERY `x ∈ ⨅ n : ℕ, I ^ n • ⊤`
    (equivalently, `a • x = x` for every `x ∈ ⨅ n : ℕ, I ^ n • ⊤`). -/
theorem krull_intersection_submodule [IsNoetherianRing R] (I : Ideal R) [Module.Finite R M] :
    ∃ a ∈ I, ∀ x ∈ ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M), (1 - a) • x = 0 := by
  set K : Submodule R M := ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)
  have : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
  have hKfg : K.FG := IsNoetherian.noetherian K
  have hKle : K ≤ I • K := (krull_intersection_smul_eq (M := M) I).ge
  obtain ⟨r, hrI, hr0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I K hKfg hKle
  refine ⟨1 - r, ?_, fun x hx => ?_⟩
  · have hneg : -(r - 1) ∈ I := I.neg_mem hrI
    convert hneg using 1; ring
  · have h1 : 1 - (1 - r) = r := by ring
    rw [h1]
    exact hr0 x hx

/-- **Krull's Intersection Theorem — Noetherian Integral Domain Form (1938)**:
    For every proper ideal `I ≠ ⊤` of a Noetherian integral domain `R`, `⨅ n : ℕ, I ^ n = ⊥`. -/
theorem krull_intersection_domain [IsNoetherianRing R] [IsDomain R] {I : Ideal R} (hI : I ≠ ⊤) :
    (⨅ n : ℕ, I ^ n) = ⊥ := by
  obtain ⟨a, haI, ha0⟩ := krull_intersection_submodule (M := R) I
  have hne : (1 : R) - a ≠ 0 := by
    intro h
    have ha1 : a = 1 := by linear_combination -h
    rw [ha1] at haI
    exact hI (Ideal.eq_top_of_isUnit_mem I haI isUnit_one)
  rw [eq_bot_iff]
  intro x hx
  have hx' : x ∈ ⨅ n : ℕ, I ^ n • (⊤ : Submodule R R) := by
    simpa [smul_eq_mul, Ideal.mul_top] using hx
  have hmul : (1 - a) * x = 0 := by simpa [smul_eq_mul] using ha0 x hx'
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- **Krull's Intersection Theorem — Jacobson Radical Form (1938)**:
    If `I` lies in the Jacobson radical `Ring.jacobson R` of a Noetherian ring `R` and `M` is a
    finitely generated `R`-module, then `⨅ n : ℕ, I ^ n • ⊤ = ⊥`. -/
theorem krull_intersection_jacobson [IsNoetherianRing R] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) [Module.Finite R M] :
    (⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)) = ⊥ := by
  obtain ⟨a, haI, ha0⟩ := krull_intersection_submodule (M := M) I
  have haJ : a ∈ Ring.jacobson R := hI haI
  have hu : IsUnit (1 - a) := by
    have h := (Ring.mem_jacobson_iff.mp haJ) (-1)
    convert h using 1; ring
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨u, hu_eq⟩ := hu
  have hux : u • x = 0 := by
    change (u : R) • x = 0
    rw [hu_eq]
    exact ha0 x hx
  have hinv := congrArg (u⁻¹ • ·) hux
  simpa using hinv

/-- **Krull's Intersection Theorem — Noetherian Local Ring Form (1938)**:
    For any proper ideal `I ≠ ⊤` in a Noetherian local ring `R` and any finitely generated
    `R`-module `M`, `⨅ n : ℕ, I ^ n • ⊤ = ⊥`, and in particular `⨅ n : ℕ, I ^ n = ⊥`. -/
theorem krull_intersection_local [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} (hI : I ≠ ⊤)
    [Module.Finite R M] :
    (⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)) = ⊥ := by
  have hImax : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  have hmaxJ : IsLocalRing.maximalIdeal R ≤ Ring.jacobson R := by
    intro x hx
    rw [Ring.mem_jacobson_iff]
    intro y
    by_contra hnu
    have h1 : x * y + 1 ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal (x * y + 1)).mpr hnu
    have h2 : x * y ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right y _ hx
    have h3 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have h := sub_mem h1 h2
      simp only [add_sub_cancel_left] at h
      exact h
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h3 isUnit_one)
  exact krull_intersection_jacobson (le_trans hImax hmaxJ)

theorem krull_intersection_local_ideal [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I ≠ ⊤) : (⨅ n : ℕ, I ^ n) = ⊥ := by
  have h := krull_intersection_local (M := R) hI
  simpa [smul_eq_mul, Ideal.mul_top] using h

/-- **Krull `I`-adic Separation of Submodules**:
    If `R` is Noetherian, `I ≤ Ring.jacobson R`, `M` is finitely generated, and `N ≤ M` is any
    submodule, then `N` is closed in the `I`-adic topology: `⨅ n : ℕ, (N ⊔ I ^ n • ⊤) = N`. -/
theorem krull_adic_separation [IsNoetherianRing R] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) [Module.Finite R M] (N : Submodule R M) :
    (⨅ n : ℕ, (N ⊔ I ^ n • (⊤ : Submodule R M))) = N := by
  refine le_antisymm ?_ (le_iInf fun _ => le_sup_left)
  have : Module.Finite R (M ⧸ N) := Module.Finite.quotient R N
  have hQ : (⨅ n : ℕ, I ^ n • (⊤ : Submodule R (M ⧸ N))) = ⊥ :=
    krull_intersection_jacobson (M := M ⧸ N) hI
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero]
  have hqx : Submodule.Quotient.mk (p := N) x ∈ ⨅ n : ℕ, I ^ n • (⊤ : Submodule R (M ⧸ N)) := by
    rw [Submodule.mem_iInf]
    intro n
    have hxn : x ∈ N ⊔ I ^ n • (⊤ : Submodule R M) := (Submodule.mem_iInf _).mp hx n
    obtain ⟨y, hyN, z, hzI, rfl⟩ := Submodule.mem_sup.mp hxn
    change N.mkQ (y + z) ∈ I ^ n • (⊤ : Submodule R (M ⧸ N))
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hyN, zero_add]
    have hmap : Submodule.map N.mkQ (I ^ n • (⊤ : Submodule R M)) ≤
        I ^ n • (⊤ : Submodule R (M ⧸ N)) := by
      rw [Submodule.map_smul'']
      exact smul_mono_right le_top
    exact hmap ⟨z, hzI, rfl⟩
  rw [hQ] at hqx
  exact hqx

end KrullIntersection

end ArtinReesKrull
