import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Wiedemann (1986) Krylov Kernel Extraction & Berlekamp-Massey Recurrence Uniqueness

Standalone Lean 4 + Mathlib formalization for `T-2682` (`D-03`):
1. Krylov annihilator ideal & monic minimal polynomial `m_{A,v}` for an endomorphism
   `A : Module.End F V` and vector `v : V` over any field `F`:
   - `krylovEval A v f = (aeval A f) v` and ideal closure (`krylovAnn A v`),
   - Existence and uniqueness of the monic minimal annihilating polynomial `m_{A,v}`
     satisfying `krylovEval A v f = 0 ↔ m_{A,v} ∣ f`,
   - Projected scalar Krylov sequence `krylovSeq u A v k = u ((A ^ k) v)` and exact
     projection identity `polySeqAction f (krylovSeq u A v) k = u ((A ^ k) (krylovEval A v f))`,
   - Divisibility `m_{u,A,v} ∣ m_{A,v}` for every linear functional `u : V →ₗ[F] F`.
2. Exact Wiedemann (1986) sparse linear-algebra theorems:
   - `wiedemann_kernel_extraction`: if `m_{A,v}(0) = 0` (`v ≠ 0`), then `m_{A,v} = X * q`
     and `w = krylovEval A v q` satisfies `w ≠ 0` and `A w = 0`,
   - `wiedemann_krylov_solve`: if `m_{A,v}(0) = c₀ ≠ 0`, then `x = (-c₀⁻¹) • krylovEval A v q`
     satisfies `A x = v`,
   - `wiedemann_iterated_kernel`: for any factor `m_{A,v} = X^r * q` with `r ≥ 1`,
     `w = krylovEval A v (X^(r - 1) * q)` satisfies `w ≠ 0` and `A w = 0`.
3. Berlekamp-Massey linear-recurrence theory over any field `F`:
   - `seqDiscrepancy s f L k = ∑ i ∈ range (L + 1), f.coeff i * s (k + i)` with linearity and shift laws,
   - **Massey (1969) Fundamental Discrepancy Theorem** (`massey_discrepancy_degree_lower_bound`):
     if a degree-`≤ L` polynomial `f` annihilates `s` on `0 ≤ k < m` and has nonzero discrepancy at `m`,
     then ANY monic degree-`L'` polynomial `g` annihilating `s` up to index `m + L` must satisfy
     `m + 1 ≤ L'` (equivalently `m + L + 1 ≤ L + L'`),
   - **Finite-prefix minimal-degree uniqueness** (`berlekamp_massey_finite_uniqueness`):
     two monic degree-`L` recurrences matching `s` on a prefix of length `N` when no nonzero
     degree-`< L` recurrence matches on that prefix must be equal (`f = g`),
   - Infinite-sequence recurrence annihilator ideal `seqAnn s` and unique monic minimal polynomial.
-/

namespace WiedemannBerlekampMassey

open scoped BigOperators
open Polynomial

/-! ## Part 1: Krylov Annihilator Ideal & Monic Minimal Polynomial -/

section KrylovAnnihilator

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Krylov evaluation `krylovEval A v f = (aeval A f) v`. -/
noncomputable def krylovEval (A : Module.End F V) (v : V) (f : Polynomial F) : V :=
  (aeval A f) v

/-- Krylov evaluation is additive in `f`. -/
theorem krylovEval_add (A : Module.End F V) (v : V) (f g : Polynomial F) :
    krylovEval A v (f + g) = krylovEval A v f + krylovEval A v g := by
  unfold krylovEval
  simp [map_add]

/-- Krylov evaluation is `F`-linear in scalar multiples `C c * f`. -/
theorem krylovEval_C_mul (A : Module.End F V) (v : V) (c : F) (f : Polynomial F) :
    krylovEval A v (C c * f) = c • krylovEval A v f := by
  unfold krylovEval
  simp [map_mul]

/-- Krylov evaluation of a constant polynomial `C c` equals `c • v`. -/
theorem krylovEval_C (A : Module.End F V) (v : V) (c : F) :
    krylovEval A v (C c) = c • v := by
  unfold krylovEval
  simp

/-- Krylov evaluation of a product: `krylovEval A v (f * g) = (aeval A f) (krylovEval A v g)`. -/
theorem krylovEval_mul (A : Module.End F V) (v : V) (f g : Polynomial F) :
    krylovEval A v (f * g) = (aeval A f) (krylovEval A v g) := by
  unfold krylovEval
  simp [map_mul]

/-- Multiplication by `X` applies the endomorphism `A`: `krylovEval A v (X * f) = A (krylovEval A v f)`. -/
theorem krylovEval_X_mul (A : Module.End F V) (v : V) (f : Polynomial F) :
    krylovEval A v (X * f) = A (krylovEval A v f) := by
  rw [krylovEval_mul]
  simp

/-- Krylov evaluation of `X^k` equals `(A ^ k) v`. -/
theorem krylovEval_X_pow (A : Module.End F V) (v : V) (k : ℕ) :
    krylovEval A v (X ^ k) = (A ^ k) v := by
  unfold krylovEval
  simp

/-- Krylov evaluation of `0` is `0`. -/
theorem krylovEval_zero (A : Module.End F V) (v : V) :
    krylovEval A v 0 = 0 := by
  unfold krylovEval
  simp

/-- The Krylov annihilator ideal `{f ∈ F[X] | (aeval A f) v = 0}`. -/
noncomputable def krylovAnn (A : Module.End F V) (v : V) : Ideal (Polynomial F) where
  carrier := {f : Polynomial F | krylovEval A v f = 0}
  add_mem' {a b} ha hb := by
    change krylovEval A v (a + b) = 0
    rw [krylovEval_add, ha, hb, add_zero]
  zero_mem' := krylovEval_zero A v
  smul_mem' c {x} hx := by
    change krylovEval A v (c * x) = 0
    rw [krylovEval_mul, hx, map_zero]

/-- Membership characterization for `krylovAnn A v`. -/
theorem mem_krylovAnn_iff (A : Module.End F V) (v : V) (f : Polynomial F) :
    f ∈ krylovAnn A v ↔ krylovEval A v f = 0 := Iff.rfl

/-- Predicate that `m` is the monic minimal annihilating polynomial of `(A, v)`. -/
def IsKrylovMinPoly (A : Module.End F V) (v : V) (m : Polynomial F) : Prop :=
  m.Monic ∧ ∀ f : Polynomial F, krylovEval A v f = 0 ↔ m ∣ f

/-- A Krylov minimal polynomial annihilates `(A, v)`. -/
theorem IsKrylovMinPoly.annihilates {A : Module.End F V} {v : V} {m : Polynomial F}
    (hm : IsKrylovMinPoly A v m) : krylovEval A v m = 0 :=
  (hm.2 m).mpr (dvd_refl m)

/-- No nonzero polynomial of strictly smaller degree can annihilate `(A, v)`. -/
theorem IsKrylovMinPoly.min_degree {A : Module.End F V} {v : V} {m f : Polynomial F}
    (hm : IsKrylovMinPoly A v m) (hf_ne : f ≠ 0) (hf_ann : krylovEval A v f = 0) :
    m.natDegree ≤ f.natDegree :=
  Polynomial.natDegree_le_of_dvd ((hm.2 f).mp hf_ann) hf_ne

/-- Existence of a monic minimal annihilating polynomial whenever some nonzero annihilator exists. -/
theorem exists_isKrylovMinPoly (A : Module.End F V) (v : V)
    (hex : ∃ f : Polynomial F, f ≠ 0 ∧ krylovEval A v f = 0) :
    ∃ m : Polynomial F, IsKrylovMinPoly A v m := by
  classical
  have hP : ∃ d : ℕ, ∃ f : Polynomial F, f ≠ 0 ∧ krylovEval A v f = 0 ∧ f.natDegree = d := by
    rcases hex with ⟨f, hf_ne, hf_ann⟩
    exact ⟨f.natDegree, f, hf_ne, hf_ann, rfl⟩
  let d₀ := Nat.find hP
  obtain ⟨p, hp_ne, hp_ann, hp_deg⟩ := Nat.find_spec hP
  have hmin : ∀ g : Polynomial F, g ≠ 0 → krylovEval A v g = 0 → d₀ ≤ g.natDegree := by
    intro g hg_ne hg_ann
    exact Nat.find_min' hP ⟨g, hg_ne, hg_ann, rfl⟩
  let m : Polynomial F := C p.leadingCoeff⁻¹ * p
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hC_ne : C p.leadingCoeff⁻¹ ≠ 0 := by
    simpa [Polynomial.C_eq_zero] using inv_ne_zero hlc_ne
  have hm_monic : m.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hm_deg : m.natDegree = d₀ := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hp_deg]
  have hm_ann : krylovEval A v m = 0 := by
    rw [krylovEval_C_mul, hp_ann, smul_zero]
  refine ⟨m, hm_monic, fun f => ⟨fun hf_ann => ?_, fun hdvd => ?_⟩⟩
  · have hdiv : f %ₘ m + m * (f /ₘ m) = f := Polynomial.modByMonic_add_div f m
    set r := f %ₘ m
    set q := f /ₘ m
    have hr_ann : krylovEval A v r = 0 := by
      have hmq : krylovEval A v (m * q) = 0 := by
        rw [mul_comm, krylovEval_mul, hm_ann, map_zero]
      have hlin : krylovEval A v (r + m * q) = krylovEval A v f := by rw [hdiv]
      rw [krylovEval_add, hmq, add_zero, hf_ann] at hlin
      exact hlin
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hlt : r.degree < m.degree := Polynomial.degree_modByMonic_lt f hm_monic
      have hnat_lt : r.natDegree < m.natDegree :=
        (Polynomial.natDegree_lt_natDegree_iff hr_ne).mpr hlt
      have hge : d₀ ≤ r.natDegree := hmin r hr_ne hr_ann
      omega
    exact ⟨q, by rw [← hdiv, hr_zero, zero_add]⟩
  · rcases hdvd with ⟨q, rfl⟩
    rw [mul_comm, krylovEval_mul, hm_ann, map_zero]

/-- Uniqueness of the monic minimal annihilating polynomial of `(A, v)`. -/
theorem isKrylovMinPoly_unique {A : Module.End F V} {v : V} {m₁ m₂ : Polynomial F}
    (h1 : IsKrylovMinPoly A v m₁) (h2 : IsKrylovMinPoly A v m₂) :
    m₁ = m₂ := by
  have hd12 : m₁ ∣ m₂ := (h1.2 m₂).mp h2.annihilates
  have hd21 : m₂ ∣ m₁ := (h2.2 m₁).mp h1.annihilates
  exact Polynomial.eq_of_monic_of_associated h1.1 h2.1 (associated_of_dvd_dvd hd12 hd21)

/-- If `v ≠ 0`, then `1 ≤ m.natDegree` for the Krylov minimal polynomial `m`. -/
theorem IsKrylovMinPoly.one_le_natDegree {A : Module.End F V} {v : V} {m : Polynomial F}
    (hm : IsKrylovMinPoly A v m) (hv : v ≠ 0) : 1 ≤ m.natDegree := by
  by_contra hlt
  have hdeg0 : m.natDegree = 0 := by omega
  have hm1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm.1 hdeg0
  have hann := hm.annihilates
  rw [hm1, ← Polynomial.C_1, krylovEval_C, one_smul] at hann
  exact hv hann

/-! ## Part 2: Exact Wiedemann (1986) Kernel Extraction & Krylov Inverse Solve -/

/-- Constant-term decomposition for any polynomial `f : Polynomial F`:
`f = X * f.divX + C (f.coeff 0)`. -/
theorem poly_eq_X_mul_divX_add_C_coeff_zero (f : Polynomial F) :
    f = X * f.divX + C (f.coeff 0) :=
  (Polynomial.X_mul_divX_add f).symm

/-- **Wiedemann (1986) Kernel-Vector Extraction Theorem**:
if the Krylov minimal polynomial `m` of `(A, v)` satisfies `m.coeff 0 = 0`,
then `w := krylovEval A v m.divX` is a **nonzero** vector in `ker(A)` (`w ≠ 0` and `A w = 0`). -/
theorem wiedemann_kernel_extraction {A : Module.End F V} {v : V} {m : Polynomial F}
    (hm : IsKrylovMinPoly A v m) (hc0 : m.coeff 0 = 0) :
    krylovEval A v m.divX ≠ 0 ∧ A (krylovEval A v m.divX) = 0 := by
  have hsplit : m = X * m.divX := by
    have h := poly_eq_X_mul_divX_add_C_coeff_zero m
    rw [hc0, map_zero, add_zero] at h
    exact h
  have hAw : A (krylovEval A v m.divX) = 0 := by
    rw [← krylovEval_X_mul, ← hsplit]
    exact hm.annihilates
  have hq_ne : m.divX ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsplit
    exact hm.1.ne_zero hsplit
  have hdeg_lt : m.divX.natDegree < m.natDegree := by
    have hdeg_eq : m.natDegree = m.divX.natDegree + 1 := by
      conv_lhs => rw [hsplit]
      rw [Polynomial.natDegree_X_mul hq_ne]
    omega
  have hw_ne : krylovEval A v m.divX ≠ 0 := by
    intro hw0
    have hge := hm.min_degree hq_ne hw0
    omega
  exact ⟨hw_ne, hAw⟩

/-- **Wiedemann (1986) Krylov Inverse Linear-System Solve**:
if the Krylov minimal polynomial `m` of `(A, v)` satisfies `m.coeff 0 ≠ 0`,
then `x := (-(m.coeff 0)⁻¹) • krylovEval A v m.divX` solves `A x = v` identically. -/
theorem wiedemann_krylov_solve {A : Module.End F V} {v : V} {m : Polynomial F}
    (hm : IsKrylovMinPoly A v m) (hc0 : m.coeff 0 ≠ 0) :
    A ((-(m.coeff 0)⁻¹) • krylovEval A v m.divX) = v := by
  have hsplit := poly_eq_X_mul_divX_add_C_coeff_zero m
  have hann : krylovEval A v (X * m.divX + C (m.coeff 0)) = 0 := by
    rw [← hsplit]
    exact hm.annihilates
  rw [krylovEval_add, krylovEval_X_mul, krylovEval_C] at hann
  have hAw : A (krylovEval A v m.divX) = -(m.coeff 0 • v) := eq_neg_of_add_eq_zero_left hann
  rw [map_smul, hAw, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- **Wiedemann Iterated Jordan-Block Kernel Extraction**:
if `m = X ^ r * q` with `r ≥ 1`, then `w := krylovEval A v (X ^ (r - 1) * q)` satisfies
`w ≠ 0` and `A w = 0`. -/
theorem wiedemann_iterated_kernel {A : Module.End F V} {v : V} {m q : Polynomial F} {r : ℕ}
    (hm : IsKrylovMinPoly A v m) (hr : 1 ≤ r) (hfac : m = X ^ r * q) :
    krylovEval A v (X ^ (r - 1) * q) ≠ 0 ∧ A (krylovEval A v (X ^ (r - 1) * q)) = 0 := by
  have hsplit : m = X * (X ^ (r - 1) * q) := by
    rw [hfac, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
  have hAw : A (krylovEval A v (X ^ (r - 1) * q)) = 0 := by
    rw [← krylovEval_X_mul, ← hsplit]
    exact hm.annihilates
  have hne : X ^ (r - 1) * q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsplit
    exact hm.1.ne_zero hsplit
  have hdeg_lt : (X ^ (r - 1) * q).natDegree < m.natDegree := by
    have hdeg_eq : m.natDegree = (X ^ (r - 1) * q).natDegree + 1 := by
      conv_lhs => rw [hsplit]
      rw [Polynomial.natDegree_X_mul hne]
    omega
  have hw_ne : krylovEval A v (X ^ (r - 1) * q) ≠ 0 := by
    intro hw0
    have hge := hm.min_degree hne hw0
    omega
  exact ⟨hw_ne, hAw⟩

end KrylovAnnihilator

/-! ## Part 3: Scalar Krylov Projection & Berlekamp-Massey Recurrence Theory -/

section BerlekampMassey

variable {F : Type*} [Field F]

/-- Linear-recurrence discrepancy of polynomial `f` (truncated at degree bound `L`)
applied to sequence `s : ℕ → F` at offset `k`:
`seqDiscrepancy s f L k = ∑ i ∈ Finset.range (L + 1), f.coeff i * s (k + i)`. -/
def seqDiscrepancy (s : ℕ → F) (f : Polynomial F) (L k : ℕ) : F :=
  ∑ i ∈ Finset.range (L + 1), f.coeff i * s (k + i)

/-- Canonical sequence action using `f.natDegree`: `polySeqAction f s k = seqDiscrepancy s f f.natDegree k`. -/
noncomputable def polySeqAction (f : Polynomial F) (s : ℕ → F) (k : ℕ) : F :=
  seqDiscrepancy s f f.natDegree k

/-- Extending `L` above `f.natDegree` does not change `seqDiscrepancy`. -/
theorem seqDiscrepancy_eq_of_natDegree_le (s : ℕ → F) (f : Polynomial F) {L : ℕ}
    (hL : f.natDegree ≤ L) (k : ℕ) :
    seqDiscrepancy s f L k = polySeqAction f s k := by
  unfold seqDiscrepancy polySeqAction
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hL))
  intro i _ hi_not
  rw [Finset.mem_range] at hi_not
  have hgt : f.natDegree < i := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

/-- Additivity of `seqDiscrepancy` in `f`. -/
theorem seqDiscrepancy_add (s : ℕ → F) (f g : Polynomial F) (L k : ℕ) :
    seqDiscrepancy s (f + g) L k = seqDiscrepancy s f L k + seqDiscrepancy s g L k := by
  unfold seqDiscrepancy
  simp_rw [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

/-- Subtraction of `seqDiscrepancy` in `f`. -/
theorem seqDiscrepancy_sub (s : ℕ → F) (f g : Polynomial F) (L k : ℕ) :
    seqDiscrepancy s (f - g) L k = seqDiscrepancy s f L k - seqDiscrepancy s g L k := by
  unfold seqDiscrepancy
  simp_rw [Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]

/-- Scalar multiplication of `seqDiscrepancy` by `C c`. -/
theorem seqDiscrepancy_C_mul (s : ℕ → F) (c : F) (f : Polynomial F) (L k : ℕ) :
    seqDiscrepancy s (C c * f) L k = c * seqDiscrepancy s f L k := by
  unfold seqDiscrepancy
  simp_rw [Polynomial.coeff_C_mul, mul_assoc, ← Finset.mul_sum]

/-- Shift property for multiplication by `X`:
`seqDiscrepancy s (X * f) (L + 1) k = seqDiscrepancy s f L (k + 1)`. -/
theorem seqDiscrepancy_X_mul (s : ℕ → F) (f : Polynomial F) (L k : ℕ) :
    seqDiscrepancy s (X * f) (L + 1) k = seqDiscrepancy s f L (k + 1) := by
  unfold seqDiscrepancy
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, zero_mul, add_zero, Polynomial.coeff_X_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hidx : k + (i + 1) = k + 1 + i := by omega
  rw [hidx]

/-- Projected scalar Krylov sequence `krylovSeq u A v k = u ((A ^ k) v)`. -/
def krylovSeq {V : Type*} [AddCommGroup V] [Module F V]
    (u : V →ₗ[F] F) (A : Module.End F V) (v : V) (k : ℕ) : F :=
  u ((A ^ k) v)

/-- Exact projection identity connecting `polySeqAction` on `krylovSeq u A v` to `krylovEval`:
`polySeqAction f (krylovSeq u A v) k = u ((A ^ k) (krylovEval A v f))`. -/
theorem polySeqAction_krylovSeq {V : Type*} [AddCommGroup V] [Module F V]
    (u : V →ₗ[F] F) (A : Module.End F V) (v : V) (f : Polynomial F) (k : ℕ) :
    polySeqAction f (krylovSeq u A v) k = u ((A ^ k) (krylovEval A v f)) := by
  have hsum : f = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow f
  unfold polySeqAction seqDiscrepancy krylovSeq
  conv_rhs => rw [hsum]
  have heval :
      krylovEval A v (∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * X ^ i) =
        ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • ((A ^ i) v) := by
    unfold krylovEval
    rw [map_sum]
    simp [LinearMap.sum_apply, map_mul, map_pow]
  rw [heval, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, smul_eq_mul]
  congr 2
  have hpow : (A ^ k) ((A ^ i) v) = (A ^ (k + i)) v := by
    rw [pow_add]
    rfl
  exact hpow.symm

/-- Every Krylov annihilator of `(A, v)` annihilates every projected scalar sequence `u(A^k v)`. -/
theorem krylovAnn_annihilates_projSeq {V : Type*} [AddCommGroup V] [Module F V]
    (u : V →ₗ[F] F) (A : Module.End F V) (v : V) {f : Polynomial F}
    (hf : krylovEval A v f = 0) (k : ℕ) :
    polySeqAction f (krylovSeq u A v) k = 0 := by
  rw [polySeqAction_krylovSeq, hf, map_zero, map_zero]

/-- **Massey (1969) Fundamental Discrepancy Degree Lower Bound**:
if `f` (`f.natDegree ≤ L`) annihilates `s` at every offset `k < m` (`seqDiscrepancy s f L k = 0`),
has **nonzero** discrepancy at offset `m` (`seqDiscrepancy s f L m ≠ 0`), and `g` is monic of
degree `L'` (`g.coeff L' = 1`) annihilating `s` at every offset `k ≤ m + L - L'`,
then `m + 1 ≤ L'` (equivalently `m + L + 1 ≤ L + L'`). -/
theorem massey_discrepancy_degree_lower_bound (s : ℕ → F) (f g : Polynomial F) (L L' m : ℕ)
    (hf_match : ∀ k < m, seqDiscrepancy s f L k = 0)
    (hf_disc : seqDiscrepancy s f L m ≠ 0)
    (hg_monic : g.coeff L' = 1)
    (hg_match : ∀ k, k + L' ≤ m + L → seqDiscrepancy s g L' k = 0) :
    m + 1 ≤ L' := by
  by_contra hlt
  have hle : L' ≤ m := by omega
  -- Evaluate double sum S = ∑_{i ≤ L} ∑_{j ≤ L'} f_i * g_j * s(m - L' + i + j) in two orders!
  let S : F :=
    ∑ i ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L' + 1),
      f.coeff i * g.coeff j * s (m - L' + i + j)
  -- Order 1: sum over j first -> every inner sum is seqDiscrepancy s g L' (m - L' + i) = 0!
  have hS_zero : S = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hinner :
        (∑ j ∈ Finset.range (L' + 1), f.coeff i * g.coeff j * s (m - L' + i + j)) =
          f.coeff i * seqDiscrepancy s g L' (m - L' + i) := by
      unfold seqDiscrepancy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hinner, hg_match (m - L' + i) (by omega), mul_zero]
  -- Order 2: swap sums -> all j < L' vanish by hf_match; j = L' equals g_{L'} * disc_f(m) = disc_f(m)!
  have hS_disc : S = seqDiscrepancy s f L m := by
    dsimp only [S]
    rw [Finset.sum_comm, Finset.sum_range_succ]
    have hhead :
        (∑ j ∈ Finset.range L', ∑ i ∈ Finset.range (L + 1),
          f.coeff i * g.coeff j * s (m - L' + i + j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      have hinner :
          (∑ i ∈ Finset.range (L + 1), f.coeff i * g.coeff j * s (m - L' + i + j)) =
            g.coeff j * seqDiscrepancy s f L (m - L' + j) := by
        unfold seqDiscrepancy
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hidx : m - L' + i + j = m - L' + j + i := by omega
        rw [hidx]
        ring
      rw [hinner, hf_match (m - L' + j) (by omega), mul_zero]
    rw [hhead, zero_add]
    unfold seqDiscrepancy
    apply Finset.sum_congr rfl
    intro i _
    have hidx : m - L' + i + L' = m + i := by omega
    rw [hidx, hg_monic, mul_one]
  exact hf_disc (hS_disc.symm.trans hS_zero)

/-- **Berlekamp-Massey Finite-Prefix Minimal-Degree Uniqueness**:
if `f` and `g` are both monic of degree `L` and both annihilate `s` on `0 ≤ k < M`,
and no nonzero polynomial of degree `< L` annihilates `s` on `0 ≤ k < M`, then `f = g`. -/
theorem berlekamp_massey_finite_uniqueness (s : ℕ → F) (f g : Polynomial F) (L M : ℕ)
    (hf_monic : f.Monic) (hf_deg : f.natDegree = L)
    (hg_monic : g.Monic) (hg_deg : g.natDegree = L)
    (hf_match : ∀ k < M, seqDiscrepancy s f L k = 0)
    (hg_match : ∀ k < M, seqDiscrepancy s g L k = 0)
    (hmin : ∀ h : Polynomial F, h ≠ 0 → h.natDegree < L →
      ∃ k < M, seqDiscrepancy s h L k ≠ 0) :
    f = g := by
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (f - g).natDegree < L := by
    have hcoeffL : (f - g).coeff L = 0 := by
      rw [Polynomial.coeff_sub, ← hf_deg, hf_monic.coeff_natDegree,
        hf_deg, ← hg_deg, hg_monic.coeff_natDegree, sub_self]
    have hle : (f - g).natDegree ≤ L := by
      calc (f - g).natDegree ≤ max f.natDegree g.natDegree := Polynomial.natDegree_sub_le f g
      _ = L := by rw [hf_deg, hg_deg, max_self]
    have hneL : (f - g).natDegree ≠ L := by
      intro heq
      have hlc : (f - g).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
      rw [Polynomial.leadingCoeff, heq] at hlc
      exact hlc hcoeffL
    omega
  obtain ⟨k, hkM, hdisc⟩ := hmin (f - g) hsub_ne hsub_deg
  have hzero : seqDiscrepancy s (f - g) L k = 0 := by
    rw [seqDiscrepancy_sub, hf_match k hkM, hg_match k hkM, sub_self]
  exact hdisc hzero

/-- Infinite-sequence linear-recurrence annihilator ideal `{f ∈ F[X] | ∀ k, polySeqAction f s k = 0}`. -/
def seqAnn (s : ℕ → F) : Ideal (Polynomial F) where
  carrier := {f : Polynomial F | ∀ k : ℕ, polySeqAction f s k = 0}
  add_mem' {a b} ha hb k := by
    set L := max a.natDegree b.natDegree
    have haL : a.natDegree ≤ L := le_max_left _ _
    have hbL : b.natDegree ≤ L := le_max_right _ _
    have habL : (a + b).natDegree ≤ L := Polynomial.natDegree_add_le a b
    rw [← seqDiscrepancy_eq_of_natDegree_le s (a + b) habL k, seqDiscrepancy_add,
      seqDiscrepancy_eq_of_natDegree_le s a haL k, seqDiscrepancy_eq_of_natDegree_le s b hbL k,
      ha k, hb k, add_zero]
  zero_mem' k := by
    unfold polySeqAction seqDiscrepancy
    simp
  smul_mem' c {x} hx := by
    change ∀ k : ℕ, polySeqAction (c * x) s k = 0
    have hmul_gen : ∀ (p : Polynomial F) (k : ℕ), polySeqAction (p * x) s k = 0 := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
          intro k
          rw [add_mul]
          set L := max (p₁ * x).natDegree (p₂ * x).natDegree
          have h1 : (p₁ * x).natDegree ≤ L := le_max_left _ _
          have h2 : (p₂ * x).natDegree ≤ L := le_max_right _ _
          have h12 : (p₁ * x + p₂ * x).natDegree ≤ L := Polynomial.natDegree_add_le _ _
          rw [← seqDiscrepancy_eq_of_natDegree_le s _ h12 k, seqDiscrepancy_add,
            seqDiscrepancy_eq_of_natDegree_le s _ h1 k, seqDiscrepancy_eq_of_natDegree_le s _ h2 k,
            ih₁ k, ih₂ k, add_zero]
      | monomial n a =>
          intro k
          have hmon : Polynomial.monomial n a * x = C a * (X ^ n * x) := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
          rw [hmon]
          have hshift : ∀ m k, seqDiscrepancy s (X ^ m * x) (x.natDegree + m) k =
              polySeqAction x s (k + m) := by
            intro m
            induction m with
            | zero =>
                intro k'
                simpa using seqDiscrepancy_eq_of_natDegree_le s x (le_refl _) k'
            | succ m' ihm =>
                intro k'
                have hX : X ^ (m' + 1) * x = X * (X ^ m' * x) := by
                  rw [pow_succ', mul_assoc]
                have hdeg : x.natDegree + (m' + 1) = (x.natDegree + m') + 1 := by omega
                rw [hX, hdeg, seqDiscrepancy_X_mul, ihm (k' + 1)]
                congr 1
                omega
          have hdeg_le : (C a * (X ^ n * x)).natDegree ≤ x.natDegree + n := by
            calc
              (C a * (X ^ n * x)).natDegree ≤ (X ^ n * x).natDegree := Polynomial.natDegree_C_mul_le a _
              _ ≤ (X ^ n).natDegree + x.natDegree := Polynomial.natDegree_mul_le
              _ ≤ n + x.natDegree := Nat.add_le_add_right (Polynomial.natDegree_X_pow_le n) _
              _ = x.natDegree + n := add_comm _ _
          rw [← seqDiscrepancy_eq_of_natDegree_le s _ hdeg_le k, seqDiscrepancy_C_mul,
            hshift n k, hx (k + n), mul_zero]
    exact hmul_gen c

/-- Predicate that `m` is the monic minimal annihilating polynomial of an infinite sequence `s`. -/
def IsSeqMinPoly (s : ℕ → F) (m : Polynomial F) : Prop :=
  m.Monic ∧ ∀ f : Polynomial F, (∀ k, polySeqAction f s k = 0) ↔ m ∣ f

/-- **Projected Scalar Minimal Polynomial Divides Full Krylov Minimal Polynomial**:
for any linear functional `u : V →ₗ[F] F`, `m_{u, A, v} ∣ m_{A, v}`. -/
theorem seqMinPoly_dvd_krylovMinPoly {V : Type*} [AddCommGroup V] [Module F V]
    (u : V →ₗ[F] F) (A : Module.End F V) (v : V) {m_v m_u : Polynomial F}
    (hm_v : IsKrylovMinPoly A v m_v)
    (hm_u : IsSeqMinPoly (krylovSeq u A v) m_u) :
    m_u ∣ m_v :=
  (hm_u.2 m_v).mp (fun k => krylovAnn_annihilates_projSeq u A v hm_v.annihilates k)

/-- Existence of a monic minimal polynomial for any linearly recurrent sequence `s : ℕ → F`. -/
theorem exists_isSeqMinPoly (s : ℕ → F)
    (hex : ∃ f : Polynomial F, f ≠ 0 ∧ ∀ k, polySeqAction f s k = 0) :
    ∃ m : Polynomial F, IsSeqMinPoly s m := by
  classical
  have hP : ∃ d : ℕ, ∃ f : Polynomial F, f ≠ 0 ∧ (∀ k, polySeqAction f s k = 0) ∧ f.natDegree = d := by
    rcases hex with ⟨f, hf_ne, hf_ann⟩
    exact ⟨f.natDegree, f, hf_ne, hf_ann, rfl⟩
  let d₀ := Nat.find hP
  obtain ⟨p, hp_ne, hp_ann, hp_deg⟩ := Nat.find_spec hP
  have hmin : ∀ g : Polynomial F, g ≠ 0 → (∀ k, polySeqAction g s k = 0) → d₀ ≤ g.natDegree := by
    intro g hg_ne hg_ann
    exact Nat.find_min' hP ⟨g, hg_ne, hg_ann, rfl⟩
  let m : Polynomial F := C p.leadingCoeff⁻¹ * p
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hm_monic : m.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hm_deg : m.natDegree = d₀ := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hp_deg]
  have hm_mem : m ∈ seqAnn s := (seqAnn s).mul_mem_left (C p.leadingCoeff⁻¹) hp_ann
  refine ⟨m, hm_monic, fun f => ⟨fun hf_ann => ?_, fun hdvd => ?_⟩⟩
  · have hdiv : f %ₘ m + m * (f /ₘ m) = f := Polynomial.modByMonic_add_div f m
    set r := f %ₘ m
    set q := f /ₘ m
    have hr_mem : r ∈ seqAnn s := by
      have hsub : r = f - q * m := by
        have : r + m * q = f := hdiv
        rw [mul_comm] at this
        exact eq_sub_of_add_eq this
      rw [hsub]
      exact (seqAnn s).sub_mem hf_ann ((seqAnn s).mul_mem_left q hm_mem)
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hlt : r.degree < m.degree := Polynomial.degree_modByMonic_lt f hm_monic
      have hnat_lt : r.natDegree < m.natDegree :=
        (Polynomial.natDegree_lt_natDegree_iff hr_ne).mpr hlt
      have hge : d₀ ≤ r.natDegree := hmin r hr_ne hr_mem
      omega
    exact ⟨q, by rw [← hdiv, hr_zero, zero_add]⟩
  · rcases hdvd with ⟨q, rfl⟩
    rw [mul_comm]
    exact (seqAnn s).mul_mem_left q hm_mem

/-- Uniqueness of the monic minimal polynomial of an infinite sequence `s`. -/
theorem isSeqMinPoly_unique {s : ℕ → F} {m₁ m₂ : Polynomial F}
    (h1 : IsSeqMinPoly s m₁) (h2 : IsSeqMinPoly s m₂) :
    m₁ = m₂ := by
  have hd12 : m₁ ∣ m₂ := (h1.2 m₂).mp ((h2.2 m₂).mpr (dvd_refl m₂))
  have hd21 : m₂ ∣ m₁ := (h2.2 m₁).mp ((h1.2 m₁).mpr (dvd_refl m₁))
  exact Polynomial.eq_of_monic_of_associated h1.1 h2.1 (associated_of_dvd_dvd hd12 hd21)

end BerlekampMassey

end WiedemannBerlekampMassey
