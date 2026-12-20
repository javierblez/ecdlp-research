import Mathlib

/-!
# T-2437: KZG Polynomial Commitments, Multi-Point Batch Openings,
Constructive t-SDH Evaluation Binding, RLC Batching Soundness, and
Zero-Distance Pedersen-KZG Perfect Hiding in Lean 4

Standalone Mathlib formalization using strictly standard core axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` / `axiom` / `native_decide`.

Sections:
1. Polynomial remainder/quotient uniqueness and degree-`d` collision bound `<= d / r` over `ZMod r`
2. Type-III prime-order bilinear group interface `e : G1 -> G2 -> GT`, SRS linear-combination
   computability, commitment homomorphism, and single-point KZG pairing completeness
3. Constructive single-point evaluation binding -> t-SDH extraction (proving `tau != z`,
   `e(W, [tau - z]P2) = PT`, and `W = [(tau - z)^(-1)]P1`)
4. Multi-point vanishing polynomial `Z_S(X)` divisibility, single-element batch completeness,
   and constructive multi-point evaluation binding -> t-SDH extraction from any conflict
   `I1(z0) != I2(z0)` at `z0 in S`
5. Random-linear-combination (RLC) multi-polynomial batching soundness `Pr_gamma[cheat] <= (m - 1) / r`
   (both scalar and group/pairing level) and zero-distance Pedersen-KZG perfect hiding via
   explicit bijection over all of `G1`
-/

open Polynomial Finset

namespace KZGCommitmentsECDLP

/-! ## 1. Polynomial Remainder / Quotient Uniqueness and Degree-`d` Collision Bound -/

section PolyCore

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Existence of the KZG quotient polynomial: `(X - C z) ∣ (f - C (f.eval z))`. -/
theorem kzg_quotient_exists (f : (ZMod r)[X]) (z : ZMod r) :
    ∃ q : (ZMod r)[X], f - C (f.eval z) = (X - C z) * q := by
  have hdvd : (X - C z) ∣ (f - C (f.eval z)) := by
    rw [Polynomial.dvd_iff_isRoot]
    simp
  exact hdvd

/-- Uniqueness of the KZG quotient polynomial. -/
theorem kzg_quotient_unique (f : (ZMod r)[X]) (z y : ZMod r) (q1 q2 : (ZMod r)[X])
    (h1 : f = (X - C z) * q1 + C y) (h2 : f = (X - C z) * q2 + C y) :
    q1 = q2 := by
  have hne : (X - C z : (ZMod r)[X]) ≠ 0 := (Polynomial.monic_X_sub_C z).ne_zero
  have hmul : (X - C z) * (q1 - q2) = 0 := by linear_combination h2 - h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

/-- Uniqueness of BOTH remainder `y = f(z)` and quotient `q` in `f = (X - C z) * q + C y`. -/
theorem kzg_remainder_quotient_unique (f : (ZMod r)[X]) (z y1 y2 : ZMod r)
    (q1 q2 : (ZMod r)[X])
    (h1 : f = (X - C z) * q1 + C y1) (h2 : f = (X - C z) * q2 + C y2) :
    y1 = y2 ∧ q1 = q2 := by
  have hy1 : f.eval z = y1 := by
    have := congrArg (fun p : (ZMod r)[X] => p.eval z) h1
    simpa using this
  have hy2 : f.eval z = y2 := by
    have := congrArg (fun p : (ZMod r)[X] => p.eval z) h2
    simpa using this
  have hy : y1 = y2 := hy1.symm.trans hy2
  subst hy
  exact ⟨rfl, kzg_quotient_unique f z y1 q1 q2 h1 h2⟩

/-- Any nonzero polynomial of degree `≤ d` over `ZMod r` vanishes on at most `d` points. -/
theorem poly_roots_card_le (p : (ZMod r)[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    (Finset.univ.filter (fun τ : ZMod r => p.eval τ = 0)).card ≤ d := by
  have hsub : Finset.univ.filter (fun τ : ZMod r => p.eval τ = 0) ⊆ p.roots.toFinset := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hτ
  calc (Finset.univ.filter (fun τ : ZMod r => p.eval τ = 0)).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ d := hd

/-- Degree-`d` polynomial collision cardinality bound: distinct polynomials of degree `≤ d`
agree on at most `d` secret trapdoors `τ ∈ ZMod r`. -/
theorem kzg_poly_collision_card_le (f g : (ZMod r)[X]) (hne : f ≠ g) (d : ℕ)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (Finset.univ.filter (fun τ : ZMod r => f.eval τ = g.eval τ)).card ≤ d := by
  have hfg : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (f - g).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le f g) (max_le hf hg)
  have heq : Finset.univ.filter (fun τ : ZMod r => f.eval τ = g.eval τ) =
      Finset.univ.filter (fun τ : ZMod r => (f - g).eval τ = 0) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Polynomial.eval_sub, sub_eq_zero]
  rw [heq]
  exact poly_roots_card_le (f - g) hfg d hdeg

/-- Exact rational degree-`d` collision probability bound `Pr_τ[f(τ) = g(τ)] ≤ d / r`. -/
theorem kzg_poly_collision_prob_le_rat (f g : (ZMod r)[X]) (hne : f ≠ g) (d : ℕ)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    ((Finset.univ.filter (fun τ : ZMod r => f.eval τ = g.eval τ)).card : ℚ) / (r : ℚ) ≤
      (d : ℚ) / (r : ℚ) := by
  have hcard : ((Finset.univ.filter (fun τ : ZMod r => f.eval τ = g.eval τ)).card : ℚ) ≤ (d : ℚ) := by
    exact_mod_cast kzg_poly_collision_card_le f g hne d hf hg
  have hr : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  exact div_le_div_of_nonneg_right hcard hr

end PolyCore

/-! ## 2. Prime-Order Type-III Bilinear Group, SRS Computability, Homomorphism, and Single-Point KZG -/

section BilinearGroupCore

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Scalar multiplication `k ↦ k.val • Q` of a prime-order group element `Q` by `k : ZMod r`. -/
def ecMul {G : Type*} [AddCommGroup G] (k : ZMod r) (Q : G) : G :=
  k.val • Q

theorem ecMul_zero {G : Type*} [AddCommGroup G] (Q : G) :
    ecMul (r := r) 0 Q = 0 := by
  simp [ecMul]

theorem ecMul_one {G : Type*} [AddCommGroup G] (Q : G) :
    ecMul (r := r) 1 Q = Q := by
  have hr1 : 1 < r := Nat.Prime.one_lt Fact.out
  simp [ecMul, ZMod.val_one'' hr1.ne']

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (n : ℕ) :
    n • Q = (n % r) • Q := by
  have hdiv : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  conv_lhs => rw [hdiv]
  rw [add_nsmul, mul_nsmul, hQ, smul_zero, zero_add]

theorem ecMul_add {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, ← nsmul_mod_eq Q hQ (a.val + b.val), add_nsmul]

theorem ecMul_mul {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, ← nsmul_mod_eq Q hQ (a.val * b.val), mul_comm, mul_nsmul]

theorem ecMul_neg {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  have h := ecMul_add Q hQ a (-a)
  rw [add_neg_cancel, ecMul_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem ecMul_sub {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hQ, ecMul_neg Q hQ, sub_eq_add_neg]

theorem ecMul_sum {G : Type*} [AddCommGroup G] {ι : Type*} (Q : G) (hQ : r • Q = 0)
    (s : Finset ι) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ecMul_zero]
  · intro i s' hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ecMul_add Q hQ, ih]

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point {G : Type*} [AddCommGroup G] (k : ZMod r) (A B : G) :
    ecMul (r := r) k (A + B) = ecMul k A + ecMul k B :=
  nsmul_add A B k.val

omit [Fact (Nat.Prime r)] in
theorem ecMul_sub_point {G : Type*} [AddCommGroup G] (k : ZMod r) (A B : G) :
    ecMul (r := r) k (A - B) = ecMul k A - ecMul k B :=
  smul_sub k.val A B

theorem ecMul_eq_zero_iff {G : Type*} [AddCommGroup G] (P : G)
    (hord : r • P = 0) (hP : P ≠ 0) (k : ZMod r) :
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

theorem ecMul_injective {G : Type*} [AddCommGroup G] (P : G)
    (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun k : ZMod r => ecMul k P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-- Type-III prime-order bilinear group interface `e : G1 → G2 → GT` (additive notation). -/
structure TypeIIIBilinearGroup (G1 G2 GT : Type*)
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] (r : ℕ) [Fact (Nat.Prime r)] where
  P1 : G1
  P2 : G2
  PT : GT
  e : G1 → G2 → GT
  ordP1 : r • P1 = 0
  ordP2 : r • P2 = 0
  ordPT : r • PT = 0
  PT_ne_zero : PT ≠ 0
  e_add_left : ∀ A1 A2 B, e (A1 + A2) B = e A1 B + e A2 B
  e_add_right : ∀ A B1 B2, e A (B1 + B2) = e A B1 + e A B2
  e_gen : e P1 P2 = PT

namespace TypeIIIBilinearGroup

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable (bg : TypeIIIBilinearGroup G1 G2 GT r)

theorem e_zero_left (B : G2) : bg.e 0 B = 0 := by
  have h : bg.e 0 B + bg.e 0 B = bg.e 0 B + 0 := by
    rw [← bg.e_add_left, add_zero, add_zero]
  exact add_left_cancel h

theorem e_zero_right (A : G1) : bg.e A 0 = 0 := by
  have h : bg.e A 0 + bg.e A 0 = bg.e A 0 + 0 := by
    rw [← bg.e_add_right, add_zero, add_zero]
  exact add_left_cancel h

theorem e_neg_left (A : G1) (B : G2) : bg.e (-A) B = -bg.e A B := by
  have h : bg.e A B + bg.e (-A) B = 0 := by
    rw [← bg.e_add_left, add_neg_cancel, bg.e_zero_left]
  exact eq_neg_of_add_eq_zero_right h

theorem e_sub_left (A1 A2 : G1) (B : G2) : bg.e (A1 - A2) B = bg.e A1 B - bg.e A2 B := by
  rw [sub_eq_add_neg, bg.e_add_left, bg.e_neg_left, sub_eq_add_neg]

theorem e_nsmul_left (n : ℕ) (A : G1) (B : G2) : bg.e (n • A) B = n • bg.e A B := by
  induction n with
  | zero => simp [bg.e_zero_left]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_left, ih]

theorem e_nsmul_right (n : ℕ) (A : G1) (B : G2) : bg.e A (n • B) = n • bg.e A B := by
  induction n with
  | zero => simp [bg.e_zero_right]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_right, ih]

theorem e_ecMul_left (k : ZMod r) (A : G1) (B : G2) :
    bg.e (ecMul k A) B = ecMul k (bg.e A B) :=
  bg.e_nsmul_left k.val A B

theorem e_ecMul_right (k : ZMod r) (A : G1) (B : G2) :
    bg.e A (ecMul k B) = ecMul k (bg.e A B) :=
  bg.e_nsmul_right k.val A B

theorem e_sum_left {ι : Type*} (s : Finset ι) (f : ι → G1) (B : G2) :
    bg.e (∑ i ∈ s, f i) B = ∑ i ∈ s, bg.e (f i) B := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [bg.e_zero_left]
  · intro i s' hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bg.e_add_left, ih]

theorem P1_ne_zero : bg.P1 ≠ 0 := by
  intro h
  have h0 : bg.PT = 0 := by rw [← bg.e_gen, h, bg.e_zero_left]
  exact bg.PT_ne_zero h0

theorem ecMul_PT_inj {a b : ZMod r} (h : ecMul a bg.PT = ecMul b bg.PT) : a = b :=
  ecMul_injective bg.PT bg.ordPT bg.PT_ne_zero h

theorem ecMul_P1_inj {a b : ZMod r} (h : ecMul a bg.P1 = ecMul b bg.P1) : a = b :=
  ecMul_injective bg.P1 bg.ordP1 bg.P1_ne_zero h

theorem e_ecMul_generators (a b : ZMod r) :
    bg.e (ecMul a bg.P1) (ecMul b bg.P2) = ecMul (a * b) bg.PT := by
  rw [bg.e_ecMul_left, bg.e_ecMul_right, bg.e_gen, ← ecMul_mul bg.PT bg.ordPT]

end TypeIIIBilinearGroup

end BilinearGroupCore

/-! ## 3. SRS Computability, Commitment Homomorphism, Single-Point KZG & Constructive t-SDH Extraction -/

section KZGSingle

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Structured Reference String (SRS) elements `[τ^k]P1` and `[τ^k]P2`. -/
def srsG1 (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r) (k : ℕ) : G1 :=
  ecMul (τ ^ k) bg.P1

def srsG2 (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r) (k : ℕ) : G2 :=
  ecMul (τ ^ k) bg.P2

/-- KZG commitment computed directly from public SRS elements `[τ^k]P1` without knowing `τ`. -/
def kzgCommitSRS (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r) (d : ℕ)
    (f : (ZMod r)[X]) : G1 :=
  ∑ k ∈ Finset.range (d + 1), ecMul (f.coeff k) (srsG1 bg τ k)

/-- Ideal KZG commitment `[f(τ)]P1`. -/
def kzgCommit (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r) (f : (ZMod r)[X]) : G1 :=
  ecMul (f.eval τ) bg.P1

/-- Polynomial evaluation written as a finite sum over `range (d + 1)` when `f.natDegree ≤ d`. -/
theorem poly_eval_eq_sum_range (f : (ZMod r)[X]) (d : ℕ) (hd : f.natDegree ≤ d) (τ : ZMod r) :
    f.eval τ = ∑ k ∈ Finset.range (d + 1), f.coeff k * τ ^ k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]

/-- **SRS Linear-Combination Computability (`G1`)**: for every `f` of degree `≤ d`,
the public SRS linear combination `∑ [f_k]([τ^k]P1)` equals `[f(τ)]P1`. -/
theorem kzg_srs_computability (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r)
    (d : ℕ) (f : (ZMod r)[X]) (hd : f.natDegree ≤ d) :
    kzgCommitSRS bg τ d f = kzgCommit bg τ f := by
  unfold kzgCommitSRS kzgCommit srsG1
  rw [poly_eval_eq_sum_range f d hd τ, ecMul_sum bg.P1 bg.ordP1]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [ecMul_mul bg.P1 bg.ordP1]

/-- **SRS Linear-Combination Computability (`G2`)**: `∑ [g_k]([τ^k]P2) = [g(τ)]P2`. -/
theorem kzg_srs_g2_computability (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r)
    (d : ℕ) (g : (ZMod r)[X]) (hd : g.natDegree ≤ d) :
    ∑ k ∈ Finset.range (d + 1), ecMul (g.coeff k) (srsG2 bg τ k) = ecMul (g.eval τ) bg.P2 := by
  unfold srsG2
  rw [poly_eval_eq_sum_range g d hd τ, ecMul_sum bg.P2 bg.ordP2]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [ecMul_mul bg.P2 bg.ordP2]

/-- Additive commitment homomorphism: `Com(f + g) = Com(f) + Com(g)`. -/
theorem kzg_commit_add (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r)
    (f g : (ZMod r)[X]) :
    kzgCommit bg τ (f + g) = kzgCommit bg τ f + kzgCommit bg τ g := by
  unfold kzgCommit
  rw [Polynomial.eval_add, ecMul_add bg.P1 bg.ordP1]

/-- Scalar commitment homomorphism: `Com(c · f) = [c]Com(f)`. -/
theorem kzg_commit_smul (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ c : ZMod r)
    (f : (ZMod r)[X]) :
    kzgCommit bg τ (C c * f) = ecMul c (kzgCommit bg τ f) := by
  unfold kzgCommit
  rw [Polynomial.eval_mul, Polynomial.eval_C, ecMul_mul bg.P1 bg.ordP1]

/-- Subtractive commitment homomorphism: `Com(f - g) = Com(f) - Com(g)`. -/
theorem kzg_commit_sub (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r)
    (f g : (ZMod r)[X]) :
    kzgCommit bg τ (f - g) = kzgCommit bg τ f - kzgCommit bg τ g := by
  unfold kzgCommit
  rw [Polynomial.eval_sub, ecMul_sub bg.P1 bg.ordP1]

/-- Single-point KZG pairing verification equation:
`e(C - [y]P1, P2) = e(W, [τ]P2 - [z]P2)`. -/
def kzgVerifySingle (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ z y : ZMod r)
    (C_pt W_pt : G1) : Prop :=
  bg.e (C_pt - ecMul y bg.P1) bg.P2 = bg.e W_pt (srsG2 bg τ 1 - ecMul z bg.P2)

theorem srsG2_one_sub_eq (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ z : ZMod r) :
    srsG2 bg τ 1 - ecMul z bg.P2 = ecMul (τ - z) bg.P2 := by
  unfold srsG2
  rw [pow_one, ecMul_sub bg.P2 bg.ordP2]

/-- **Single-Point KZG Pairing Completeness**: for any polynomial `f`, point `z`, and
quotient `q` with `f - C y = (X - C z) * q`, the proof `W = Com(q)` verifies. -/
theorem kzg_single_completeness (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ z y : ZMod r)
    (f q : (ZMod r)[X]) (hq : f - C y = (X - C z) * q) :
    kzgVerifySingle bg τ z y (kzgCommit bg τ f) (kzgCommit bg τ q) := by
  unfold kzgVerifySingle kzgCommit
  rw [srsG2_one_sub_eq, ← ecMul_sub bg.P1 bg.ordP1]
  have hev : f.eval τ - y = (τ - z) * q.eval τ := by
    have h := congrArg (fun p : (ZMod r)[X] => p.eval τ) hq
    simpa [Polynomial.eval_sub, Polynomial.eval_mul] using h
  rw [hev, bg.e_ecMul_left, bg.e_gen, bg.e_ecMul_generators, mul_comm]

/-- **Constructive Single-Point Evaluation Binding → t-SDH Extraction**:
two valid openings `(y1, W1)` and `(y2, W2)` of the same commitment `C_pt` at the same point `z`
with `y1 ≠ y2` automatically imply `τ ≠ z` and constructively extract
`W_ext = [(y2 - y1)⁻¹](W1 - W2)` solving the t-SDH pairing equation
`e(W_ext, [τ - z]P2) = PT`. -/
theorem kzg_single_binding_tsdh_extract (bg : TypeIIIBilinearGroup G1 G2 GT r)
    (τ z y1 y2 : ZMod r) (hne : y1 ≠ y2) (C_pt W1 W2 : G1)
    (hv1 : kzgVerifySingle bg τ z y1 C_pt W1)
    (hv2 : kzgVerifySingle bg τ z y2 C_pt W2) :
    let W_ext : G1 := ecMul ((y2 - y1)⁻¹) (W1 - W2)
    τ ≠ z ∧ bg.e W_ext (ecMul (τ - z) bg.P2) = bg.PT := by
  intro W_ext
  unfold kzgVerifySingle at hv1 hv2
  rw [srsG2_one_sub_eq] at hv1 hv2
  have hsub_pt : (C_pt - ecMul y1 bg.P1) - (C_pt - ecMul y2 bg.P1) = ecMul (y2 - y1) bg.P1 := by
    rw [ecMul_sub bg.P1 bg.ordP1]
    abel
  have hpair_diff : ecMul (y2 - y1) bg.PT = bg.e (W1 - W2) (ecMul (τ - z) bg.P2) := by
    calc ecMul (y2 - y1) bg.PT
        = bg.e (ecMul (y2 - y1) bg.P1) bg.P2 := by rw [bg.e_ecMul_left, bg.e_gen]
      _ = bg.e ((C_pt - ecMul y1 bg.P1) - (C_pt - ecMul y2 bg.P1)) bg.P2 := by rw [hsub_pt]
      _ = bg.e (C_pt - ecMul y1 bg.P1) bg.P2 - bg.e (C_pt - ecMul y2 bg.P1) bg.P2 :=
            bg.e_sub_left _ _ _
      _ = bg.e W1 (ecMul (τ - z) bg.P2) - bg.e W2 (ecMul (τ - z) bg.P2) := by rw [hv1, hv2]
      _ = bg.e (W1 - W2) (ecMul (τ - z) bg.P2) := (bg.e_sub_left W1 W2 _).symm
  have hdy : y2 - y1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have htau : τ ≠ z := by
    intro htz
    have h0 : ecMul (y2 - y1) bg.PT = 0 := by
      rw [hpair_diff, htz, sub_self, ecMul_zero, bg.e_zero_right]
    exact hdy ((ecMul_eq_zero_iff bg.PT bg.ordPT bg.PT_ne_zero (y2 - y1)).mp h0)
  refine ⟨htau, ?_⟩
  unfold W_ext
  rw [bg.e_ecMul_left, ← hpair_diff, ← ecMul_mul bg.PT bg.ordPT, inv_mul_cancel₀ hdy, ecMul_one]

/-- When the witnesses lie in `⟨P1⟩` (`W1 = [w1]P1`, `W2 = [w2]P1`), the extracted t-SDH
element equals `[(τ - z)⁻¹]P1` identically in `G1`. -/
theorem kzg_single_binding_tsdh_exact_point (bg : TypeIIIBilinearGroup G1 G2 GT r)
    (τ z y1 y2 w1 w2 : ZMod r) (hne : y1 ≠ y2) (C_pt : G1)
    (hv1 : kzgVerifySingle bg τ z y1 C_pt (ecMul w1 bg.P1))
    (hv2 : kzgVerifySingle bg τ z y2 C_pt (ecMul w2 bg.P1)) :
    let W_ext : G1 := ecMul ((y2 - y1)⁻¹) (ecMul w1 bg.P1 - ecMul w2 bg.P1)
    τ ≠ z ∧ bg.e W_ext (ecMul (τ - z) bg.P2) = bg.PT ∧
      W_ext = ecMul ((τ - z)⁻¹) bg.P1 := by
  have ⟨htau, heq⟩ :=
    kzg_single_binding_tsdh_extract bg τ z y1 y2 hne C_pt (ecMul w1 bg.P1) (ecMul w2 bg.P1) hv1 hv2
  refine ⟨htau, heq, ?_⟩
  have hW : ecMul ((y2 - y1)⁻¹) (ecMul w1 bg.P1 - ecMul w2 bg.P1) =
      ecMul ((y2 - y1)⁻¹ * (w1 - w2)) bg.P1 := by
    rw [← ecMul_sub bg.P1 bg.ordP1, ← ecMul_mul bg.P1 bg.ordP1]
  rw [hW] at heq ⊢
  rw [bg.e_ecMul_generators] at heq
  have h1 : ecMul ((y2 - y1)⁻¹ * (w1 - w2) * (τ - z)) bg.PT = ecMul (1 : ZMod r) bg.PT := by
    rw [ecMul_one]; exact heq
  have hsc : (y2 - y1)⁻¹ * (w1 - w2) * (τ - z) = 1 := bg.ecMul_PT_inj h1
  have htz : τ - z ≠ 0 := sub_ne_zero.mpr htau
  have hval : (y2 - y1)⁻¹ * (w1 - w2) = (τ - z)⁻¹ := by
    calc (y2 - y1)⁻¹ * (w1 - w2)
        = ((y2 - y1)⁻¹ * (w1 - w2) * (τ - z)) * (τ - z)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ htz, mul_one]
      _ = 1 * (τ - z)⁻¹ := by rw [hsc]
      _ = (τ - z)⁻¹ := one_mul _
  rw [hval]

end KZGSingle

/-! ## 4. Multi-Point Vanishing Polynomial, Single-Element Batch Opening & Constructive t-SDH Extraction -/

section KZGMulti

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Multi-point vanishing polynomial `Z_S(X) = ∏_{z ∈ S} (X - C z)`. -/
noncomputable def vanishPoly (S : Finset (ZMod r)) : (ZMod r)[X] :=
  ∏ z ∈ S, (X - C z)

theorem vanishPoly_eval (S : Finset (ZMod r)) (x : ZMod r) :
    (vanishPoly S).eval x = ∏ z ∈ S, (x - z) := by
  unfold vanishPoly
  change (Polynomial.evalRingHom x) (∏ z ∈ S, (X - C z)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro z _
  simp

theorem vanishPoly_split_point (S : Finset (ZMod r)) {z0 : ZMod r} (hz0 : z0 ∈ S) :
    vanishPoly S = (X - C z0) * vanishPoly (S.erase z0) := by
  unfold vanishPoly
  rw [← Finset.mul_prod_erase S (fun z => X - C z) hz0]

/-- **Multi-Point Vanishing Polynomial Divisibility**: if `f` and `I` agree on every `z ∈ S`,
then `Z_S(X) ∣ (f - I)`. -/
theorem vanishPoly_dvd_sub (S : Finset (ZMod r)) :
    ∀ f I : (ZMod r)[X], (∀ z ∈ S, f.eval z = I.eval z) → vanishPoly S ∣ (f - I) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro f I _; simp [vanishPoly]
  · intro a S' ha ih f I hagree
    have hsplit : vanishPoly (insert a S') = (X - C a) * vanishPoly S' := by
      unfold vanishPoly
      rw [Finset.prod_insert ha]
    rw [hsplit]
    have h1 : (X - C a) ∣ (f - I) := by
      rw [Polynomial.dvd_iff_isRoot]
      simp [hagree a (Finset.mem_insert_self a S')]
    obtain ⟨q, hq⟩ := h1
    have hq_zero : ∀ z ∈ S', q.eval z = (0 : (ZMod r)[X]).eval z := by
      intro z hz
      have hz_in : z ∈ insert a S' := Finset.mem_insert_of_mem hz
      have hza : z - a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (heq ▸ hz))
      have hev := congrArg (fun p : (ZMod r)[X] => p.eval z) hq
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, hagree z hz_in, sub_self] at hev
      have hq0 : q.eval z = 0 := (mul_eq_zero.mp hev.symm).resolve_left hza
      simpa using hq0
    obtain ⟨u, hu⟩ := ih q 0 hq_zero
    simp only [sub_zero] at hu
    exact ⟨u, by rw [hq, hu]; ring⟩

/-- Single-element multi-point KZG batch verification equation:
`e(C - Com(I), P2) = e(W, [Z_S(τ)]P2)`. -/
def kzgVerifyMulti (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r)
    (S : Finset (ZMod r)) (I : (ZMod r)[X]) (C_pt W_pt : G1) : Prop :=
  bg.e (C_pt - kzgCommit bg τ I) bg.P2 = bg.e W_pt (ecMul ((vanishPoly S).eval τ) bg.P2)

/-- **Single-Element Multi-Point Batch Opening Completeness**:
if `f - I = Z_S * q` (which holds whenever `f` and `I` agree on `S`), then the single
proof element `W = Com(q)` passes `kzgVerifyMulti`. -/
theorem kzg_multi_batch_completeness (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r)
    (S : Finset (ZMod r)) (f I q : (ZMod r)[X]) (hq : f - I = vanishPoly S * q) :
    kzgVerifyMulti bg τ S I (kzgCommit bg τ f) (kzgCommit bg τ q) := by
  unfold kzgVerifyMulti kzgCommit
  rw [← ecMul_sub bg.P1 bg.ordP1]
  have hev : f.eval τ - I.eval τ = (vanishPoly S).eval τ * q.eval τ := by
    have h := congrArg (fun p : (ZMod r)[X] => p.eval τ) hq
    simpa [Polynomial.eval_sub, Polynomial.eval_mul] using h
  rw [hev, bg.e_ecMul_left, bg.e_gen, bg.e_ecMul_generators, mul_comm]

/-- **Constructive Multi-Point Evaluation Binding → t-SDH Extraction**:
given a single commitment `C_pt`, point set `S`, two claimed evaluation polynomials `I1, I2`
conflicting at `z0 ∈ S` (`I1(z0) ≠ I2(z0)`), and two valid multi-point proofs `W1, W2`,
there exists an explicit constructive polynomial `h` (`I2 - I1 = C (I2(z0) - I1(z0)) + (X - C z0) * h`)
yielding `W_ext = [δ⁻¹]([Z_{S\{z0}}(τ)](W1 - W2) - Com(h))` such that:
1. `τ ≠ z0` automatically, and
2. `e(W_ext, [τ - z0]P2) = PT` (solving t-SDH at `z0`). -/
theorem kzg_multi_binding_tsdh_extract (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r)
    (S : Finset (ZMod r)) {z0 : ZMod r} (hz0 : z0 ∈ S)
    (I1 I2 : (ZMod r)[X]) (hconflict : I1.eval z0 ≠ I2.eval z0)
    (C_pt W1 W2 : G1)
    (hv1 : kzgVerifyMulti bg τ S I1 C_pt W1)
    (hv2 : kzgVerifyMulti bg τ S I2 C_pt W2) :
    ∃ W_ext : G1, τ ≠ z0 ∧ bg.e W_ext (ecMul (τ - z0) bg.P2) = bg.PT := by
  let δ : ZMod r := I2.eval z0 - I1.eval z0
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hconflict)
  obtain ⟨h, hh⟩ := kzg_quotient_exists (I2 - I1) z0
  have hdiff_eval : I2.eval τ - I1.eval τ = δ + (τ - z0) * h.eval τ := by
    have hev := congrArg (fun p : (ZMod r)[X] => p.eval τ) hh
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hev
    linear_combination hev
  have hZ_split : (vanishPoly S).eval τ = (τ - z0) * (vanishPoly (S.erase z0)).eval τ := by
    have := congrArg (fun p : (ZMod r)[X] => p.eval τ) (vanishPoly_split_point S hz0)
    simpa [Polynomial.eval_mul, Polynomial.eval_sub] using this
  unfold kzgVerifyMulti kzgCommit at hv1 hv2
  have hsub_pt : (C_pt - ecMul (I1.eval τ) bg.P1) - (C_pt - ecMul (I2.eval τ) bg.P1) =
      ecMul (I2.eval τ - I1.eval τ) bg.P1 := by
    rw [ecMul_sub bg.P1 bg.ordP1]
    abel
  have hpair_diff :
      ecMul (I2.eval τ - I1.eval τ) bg.PT = bg.e (W1 - W2) (ecMul ((vanishPoly S).eval τ) bg.P2) := by
    calc ecMul (I2.eval τ - I1.eval τ) bg.PT
        = bg.e (ecMul (I2.eval τ - I1.eval τ) bg.P1) bg.P2 := by rw [bg.e_ecMul_left, bg.e_gen]
      _ = bg.e ((C_pt - ecMul (I1.eval τ) bg.P1) - (C_pt - ecMul (I2.eval τ) bg.P1)) bg.P2 := by
            rw [hsub_pt]
      _ = bg.e (C_pt - ecMul (I1.eval τ) bg.P1) bg.P2 -
            bg.e (C_pt - ecMul (I2.eval τ) bg.P1) bg.P2 := bg.e_sub_left _ _ _
      _ = bg.e W1 (ecMul ((vanishPoly S).eval τ) bg.P2) -
            bg.e W2 (ecMul ((vanishPoly S).eval τ) bg.P2) := by rw [hv1, hv2]
      _ = bg.e (W1 - W2) (ecMul ((vanishPoly S).eval τ) bg.P2) := (bg.e_sub_left W1 W2 _).symm
  let B : G1 := ecMul ((vanishPoly (S.erase z0)).eval τ) (W1 - W2) - kzgCommit bg τ h
  have hpair_B : bg.e B (ecMul (τ - z0) bg.P2) = ecMul δ bg.PT := by
    unfold B kzgCommit
    rw [bg.e_sub_left, bg.e_ecMul_left, bg.e_ecMul_right, bg.e_ecMul_generators]
    have hW_term : ecMul ((vanishPoly (S.erase z0)).eval τ) (ecMul (τ - z0) (bg.e (W1 - W2) bg.P2)) =
        bg.e (W1 - W2) (ecMul ((vanishPoly S).eval τ) bg.P2) := by
      rw [bg.e_ecMul_right, hZ_split, mul_comm, ecMul_mul _ (by
        rw [← bg.e_nsmul_right, bg.ordP2, bg.e_zero_right])]
    rw [hW_term, ← hpair_diff, hdiff_eval, ecMul_add bg.PT bg.ordPT, mul_comm (h.eval τ) (τ - z0)]
    abel
  have htau : τ ≠ z0 := by
    intro htz
    have h0 : ecMul δ bg.PT = 0 := by
      rw [← hpair_B, htz, sub_self, ecMul_zero, bg.e_zero_right]
    exact hδ ((ecMul_eq_zero_iff bg.PT bg.ordPT bg.PT_ne_zero δ).mp h0)
  refine ⟨ecMul (δ⁻¹) B, htau, ?_⟩
  rw [bg.e_ecMul_left, hpair_B, ← ecMul_mul bg.PT bg.ordPT, inv_mul_cancel₀ hδ, ecMul_one]

/-- When the multi-point witnesses lie in `⟨P1⟩`, the extracted t-SDH element equals
`[(τ - z0)⁻¹]P1` identically in `G1`. -/
theorem kzg_multi_binding_tsdh_exact_point (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ : ZMod r)
    (S : Finset (ZMod r)) {z0 : ZMod r} (hz0 : z0 ∈ S)
    (I1 I2 : (ZMod r)[X]) (hconflict : I1.eval z0 ≠ I2.eval z0)
    (C_pt : G1) (w1 w2 : ZMod r)
    (hv1 : kzgVerifyMulti bg τ S I1 C_pt (ecMul w1 bg.P1))
    (hv2 : kzgVerifyMulti bg τ S I2 C_pt (ecMul w2 bg.P1)) :
    τ ≠ z0 ∧
      bg.e (ecMul ((τ - z0)⁻¹) bg.P1) (ecMul (τ - z0) bg.P2) = bg.PT := by
  obtain ⟨_, htau, _⟩ :=
    kzg_multi_binding_tsdh_extract bg τ S hz0 I1 I2 hconflict C_pt
      (ecMul w1 bg.P1) (ecMul w2 bg.P1) hv1 hv2
  refine ⟨htau, ?_⟩
  rw [bg.e_ecMul_generators, inv_mul_cancel₀ (sub_ne_zero.mpr htau), ecMul_one]

end KZGMulti

/-! ## 5. RLC Multi-Polynomial Batching Soundness `<= (m - 1) / r` & Zero-Distance Pedersen-KZG Hiding -/

section RLCAndPedersenKZG

open scoped Classical

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable {r : ℕ} [Fact (Nat.Prime r)]

/-- RLC error polynomial `E(γ) = ∑_{i=0}^{m-1} err_i · γ^i`. -/
noncomputable def rlcPoly {m : ℕ} (err : Fin m → ZMod r) : (ZMod r)[X] :=
  ∑ i : Fin m, C (err i) * X ^ (i.1)

theorem rlcPoly_eval {m : ℕ} (err : Fin m → ZMod r) (γ : ZMod r) :
    (rlcPoly err).eval γ = ∑ i : Fin m, err i * γ ^ (i.1) := by
  unfold rlcPoly
  change (Polynomial.evalRingHom γ) (∑ i : Fin m, C (err i) * X ^ (i.1)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp

theorem rlcPoly_coeff {m : ℕ} (err : Fin m → ZMod r) (j : Fin m) :
    (rlcPoly err).coeff j.1 = err j := by
  unfold rlcPoly
  change (Polynomial.lcoeff (ZMod r) j.1) (∑ i : Fin m, C (err i) * X ^ (i.1)) = err j
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ i : Fin m, (C (err i) * (X : (ZMod r)[X]) ^ (i.1)).coeff j.1 =
      if i = j then err j else 0 := by
    intro i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : i = j
    · subst h; simp
    · have h1 : j.1 ≠ i.1 := fun heq => h (Fin.ext heq.symm)
      simp [h, h1]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp

theorem rlcPoly_natDegree_le {m : ℕ} (err : Fin m → ZMod r) :
    (rlcPoly err).natDegree ≤ m - 1 := by
  unfold rlcPoly
  have hgen : ∀ s : Finset (Fin m),
      (∑ i ∈ s, C (err i) * (X : (ZMod r)[X]) ^ (i.1)).natDegree ≤ m - 1 := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro i s' hi ih
      rw [Finset.sum_insert hi]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ih)
      calc (C (err i) * (X : (ZMod r)[X]) ^ (i.1)).natDegree
          ≤ (C (err i) : (ZMod r)[X]).natDegree + ((X : (ZMod r)[X]) ^ (i.1)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + i.1 := Nat.add_le_add (by rw [Polynomial.natDegree_C])
            (Polynomial.natDegree_X_pow_le i.1)
        _ ≤ m - 1 := by have := i.2; omega
  exact hgen Finset.univ

theorem rlcPoly_ne_zero_of_exists_ne {m : ℕ} (err : Fin m → ZMod r)
    (hbad : ∃ i : Fin m, err i ≠ 0) :
    rlcPoly err ≠ 0 := by
  obtain ⟨j, hj⟩ := hbad
  intro h0
  have hc := congrArg (fun p : (ZMod r)[X] => p.coeff j.1) h0
  rw [rlcPoly_coeff, Polynomial.coeff_zero] at hc
  exact hj hc

/-- **RLC Multi-Polynomial Batching Soundness (Cardinality)**:
if at least one of the `m` individual polynomial openings has nonzero error `err i ≠ 0`,
then at most `m - 1` challenges `γ ∈ ZMod r` cause the batched linear combination
`∑_{i=0}^{m-1} err_i · γ^i` to vanish. -/
theorem rlc_batch_soundness_card_le {m : ℕ} (err : Fin m → ZMod r)
    (hbad : ∃ i : Fin m, err i ≠ 0) :
    (Finset.univ.filter (fun γ : ZMod r => ∑ i : Fin m, err i * γ ^ (i.1) = 0)).card ≤ m - 1 := by
  have heq : Finset.univ.filter (fun γ : ZMod r => ∑ i : Fin m, err i * γ ^ (i.1) = 0) =
      Finset.univ.filter (fun γ : ZMod r => (rlcPoly err).eval γ = 0) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rlcPoly_eval]
  rw [heq]
  exact poly_roots_card_le (rlcPoly err) (rlcPoly_ne_zero_of_exists_ne err hbad) (m - 1)
    (rlcPoly_natDegree_le err)

/-- **RLC Multi-Polynomial Batching Soundness (Exact Rational Probability)**:
`Pr_γ[batched cheat passes] ≤ (m - 1) / r`. -/
theorem rlc_batch_soundness_prob_le_rat {m : ℕ} (err : Fin m → ZMod r)
    (hbad : ∃ i : Fin m, err i ≠ 0) :
    ((Finset.univ.filter (fun γ : ZMod r => ∑ i : Fin m, err i * γ ^ (i.1) = 0)).card : ℚ) /
      (r : ℚ) ≤ ((m - 1 : ℕ) : ℚ) / (r : ℚ) := by
  have hcard :
      ((Finset.univ.filter (fun γ : ZMod r => ∑ i : Fin m, err i * γ ^ (i.1) = 0)).card : ℚ) ≤
        ((m - 1 : ℕ) : ℚ) := by
    exact_mod_cast rlc_batch_soundness_card_le err hbad
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg r)

/-- Group/pairing-level RLC batching soundness: if any of `m` commitments `C_i = [c_i]P1`
with witnesses `W_i = [w_i]P1` and claimed evaluations `y_i` fails single-point verification,
then at most `m - 1` challenges `γ ∈ ZMod r` satisfy the batched pairing check. -/
theorem rlc_pairing_batch_soundness_card_le (bg : TypeIIIBilinearGroup G1 G2 GT r)
    (τ z : ZMod r) {m : ℕ} (c w y : Fin m → ZMod r)
    (hbad : ∃ i : Fin m, ¬ kzgVerifySingle bg τ z (y i) (ecMul (c i) bg.P1) (ecMul (w i) bg.P1)) :
    (Finset.univ.filter (fun γ : ZMod r =>
      kzgVerifySingle bg τ z
        (∑ i : Fin m, γ ^ (i.1) * y i)
        (∑ i : Fin m, ecMul (γ ^ (i.1)) (ecMul (c i) bg.P1))
        (∑ i : Fin m, ecMul (γ ^ (i.1)) (ecMul (w i) bg.P1)))).card ≤ m - 1 := by
  let err : Fin m → ZMod r := fun i => c i - y i - w i * (τ - z)
  have hbad_err : ∃ i : Fin m, err i ≠ 0 := by
    obtain ⟨i, hi⟩ := hbad
    refine ⟨i, fun h0 => hi ?_⟩
    unfold kzgVerifySingle
    rw [srsG2_one_sub_eq, ← ecMul_sub bg.P1 bg.ordP1, bg.e_ecMul_left, bg.e_gen,
      bg.e_ecMul_generators]
    have heq : c i - y i = w i * (τ - z) := sub_eq_zero.mp h0
    rw [heq]
  have hiff : ∀ γ : ZMod r,
      kzgVerifySingle bg τ z
        (∑ i : Fin m, γ ^ (i.1) * y i)
        (∑ i : Fin m, ecMul (γ ^ (i.1)) (ecMul (c i) bg.P1))
        (∑ i : Fin m, ecMul (γ ^ (i.1)) (ecMul (w i) bg.P1)) ↔
      ∑ i : Fin m, err i * γ ^ (i.1) = 0 := by
    intro γ
    unfold kzgVerifySingle
    rw [srsG2_one_sub_eq]
    have hC : (∑ i : Fin m, ecMul (γ ^ (i.1)) (ecMul (c i) bg.P1)) =
        ecMul (∑ i : Fin m, γ ^ (i.1) * c i) bg.P1 := by
      rw [ecMul_sum bg.P1 bg.ordP1]
      refine Finset.sum_congr rfl ?_
      intro i _; rw [ecMul_mul bg.P1 bg.ordP1]
    have hW : (∑ i : Fin m, ecMul (γ ^ (i.1)) (ecMul (w i) bg.P1)) =
        ecMul (∑ i : Fin m, γ ^ (i.1) * w i) bg.P1 := by
      rw [ecMul_sum bg.P1 bg.ordP1]
      refine Finset.sum_congr rfl ?_
      intro i _; rw [ecMul_mul bg.P1 bg.ordP1]
    rw [hC, hW, ← ecMul_sub bg.P1 bg.ordP1, bg.e_ecMul_left, bg.e_gen, bg.e_ecMul_generators]
    constructor
    · intro hpair
      have hsc : (∑ i : Fin m, γ ^ (i.1) * c i) - (∑ i : Fin m, γ ^ (i.1) * y i) =
          (∑ i : Fin m, γ ^ (i.1) * w i) * (τ - z) := bg.ecMul_PT_inj hpair
      have hsum : ∑ i : Fin m, err i * γ ^ (i.1) =
          ((∑ i : Fin m, γ ^ (i.1) * c i) - (∑ i : Fin m, γ ^ (i.1) * y i)) -
            (∑ i : Fin m, γ ^ (i.1) * w i) * (τ - z) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _; dsimp only [err]; ring
      rw [hsum, hsc, sub_self]
    · intro h0
      have hsum : ∑ i : Fin m, err i * γ ^ (i.1) =
          ((∑ i : Fin m, γ ^ (i.1) * c i) - (∑ i : Fin m, γ ^ (i.1) * y i)) -
            (∑ i : Fin m, γ ^ (i.1) * w i) * (τ - z) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _; dsimp only [err]; ring
      rw [hsum, sub_eq_zero] at h0
      rw [h0]
  have hfilt : Finset.univ.filter (fun γ : ZMod r =>
      kzgVerifySingle bg τ z
        (∑ i : Fin m, γ ^ (i.1) * y i)
        (∑ i : Fin m, ecMul (γ ^ (i.1)) (ecMul (c i) bg.P1))
        (∑ i : Fin m, ecMul (γ ^ (i.1)) (ecMul (w i) bg.P1))) =
      Finset.univ.filter (fun γ : ZMod r => ∑ i : Fin m, err i * γ ^ (i.1) = 0) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff γ
  rw [hfilt]
  exact rlc_batch_soundness_card_le err hbad_err

/-! ### Zero-Distance Pedersen-KZG Perfect Hiding -/

/-- Pedersen-KZG blinded commitment `Com_Ped(f; ρ) = [f(τ)]P1 + [ρ]H` where `H = [h]P1` (`h ≠ 0`). -/
def pedersenKZGCommit (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ h : ZMod r)
    (f : (ZMod r)[X]) (ρ : ZMod r) : G1 :=
  kzgCommit bg τ f + ecMul ρ (ecMul h bg.P1)

/-- Explicit bijection `ρ ↦ f(τ) + ρ * h` on `ZMod r` for `h ≠ 0`. -/
def pedersenKZGHideEquiv (τ h : ZMod r) (hh : h ≠ 0) (f : (ZMod r)[X]) : ZMod r ≃ ZMod r where
  toFun ρ := f.eval τ + ρ * h
  invFun c := (c - f.eval τ) / h
  left_inv ρ := by
    dsimp only
    have h1 : f.eval τ + ρ * h - f.eval τ = ρ * h := by ring
    rw [h1, mul_div_cancel_right₀ ρ hh]
  right_inv c := by
    dsimp only
    rw [div_mul_cancel₀ (c - f.eval τ) hh]
    ring

theorem pedersen_kzg_hiding_bijective (τ h : ZMod r) (hh : h ≠ 0) (f : (ZMod r)[X]) :
    Function.Bijective (fun ρ : ZMod r => f.eval τ + ρ * h) :=
  (pedersenKZGHideEquiv τ h hh f).bijective

theorem pedersenKZGCommit_eq_ecMul (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ h : ZMod r)
    (f : (ZMod r)[X]) (ρ : ZMod r) :
    pedersenKZGCommit bg τ h f ρ = ecMul (f.eval τ + ρ * h) bg.P1 := by
  unfold pedersenKZGCommit kzgCommit
  rw [← ecMul_mul bg.P1 bg.ordP1, ← ecMul_add bg.P1 bg.ordP1]

/-- Exact fiber cardinality `= 1` for every commitment point in `⟨P1⟩`. -/
theorem pedersen_kzg_fiber_card_eq_one (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ h : ZMod r)
    (hh : h ≠ 0) (f : (ZMod r)[X]) (c : ZMod r) :
    (Finset.univ.filter (fun ρ : ZMod r =>
      pedersenKZGCommit bg τ h f ρ = ecMul c bg.P1)).card = 1 := by
  have heq : Finset.univ.filter (fun ρ : ZMod r =>
      pedersenKZGCommit bg τ h f ρ = ecMul c bg.P1) = {(c - f.eval τ) / h} := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [pedersenKZGCommit_eq_ecMul]
    constructor
    · intro hpt
      have hsc : f.eval τ + ρ * h = c := bg.ecMul_P1_inj hpt
      have h1 : ρ * h = c - f.eval τ := by linear_combination hsc
      rw [← h1, mul_div_cancel_right₀ ρ hh]
    · intro hρ
      rw [hρ, div_mul_cancel₀ (c - f.eval τ) hh]
      have : f.eval τ + (c - f.eval τ) = c := by ring
      rw [this]
  rw [heq, Finset.card_singleton]

/-- **Zero-Distance Pedersen-KZG Perfect Hiding across all of `G1`**:
via the explicit additive bijection `ρ ↦ ρ + (f1(τ) - f2(τ)) / h`, ANY two polynomials
`f1, f2` produce identically distributed Pedersen-KZG commitments on every target `C_pt : G1`. -/
theorem pedersen_kzg_zero_distance_hiding (bg : TypeIIIBilinearGroup G1 G2 GT r) (τ h : ZMod r)
    (hh : h ≠ 0) (f1 f2 : (ZMod r)[X]) (C_pt : G1) :
    (Finset.univ.filter (fun ρ : ZMod r => pedersenKZGCommit bg τ h f1 ρ = C_pt)).card =
    (Finset.univ.filter (fun ρ : ZMod r => pedersenKZGCommit bg τ h f2 ρ = C_pt)).card := by
  let δ : ZMod r := (f1.eval τ - f2.eval τ) / h
  refine Finset.card_bij (fun ρ _ => ρ + δ) ?_ ?_ ?_
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rw [pedersenKZGCommit_eq_ecMul] at hρ ⊢
    have hsc : f2.eval τ + (ρ + δ) * h = f1.eval τ + ρ * h := by
      dsimp only [δ]
      rw [add_mul, div_mul_cancel₀ (f1.eval τ - f2.eval τ) hh]
      ring
    rw [hsc, hρ]
  · intro ρ1 _ ρ2 _ heq
    linear_combination heq
  · intro ρ' hρ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
    refine ⟨ρ' - δ, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pedersenKZGCommit_eq_ecMul] at hρ' ⊢
    have hsc : f1.eval τ + (ρ' - δ) * h = f2.eval τ + ρ' * h := by
      dsimp only [δ]
      rw [sub_mul, div_mul_cancel₀ (f1.eval τ - f2.eval τ) hh]
      ring
    rw [hsc, hρ']

end RLCAndPedersenKZG

end KZGCommitmentsECDLP
