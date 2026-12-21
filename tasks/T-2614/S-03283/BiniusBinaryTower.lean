import Mathlib

/-!
# Binius (Diamond-Posen, EUROCRYPT 2025) Recursive Wiedemann Binary Tower `GF(2^{2^k})`,
# Frobenius Homomorphism, Karatsuba Tower Multiplication, & Small-Field Multilinear Packing

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Recursive Wiedemann Binary Tower `BT k = GF(2^{2^k})`** (`X_0^2 = X_0 + 1`, `X_k^2 = X_{k-1}*X_k + 1`):
   - Explicit tower arithmetic `btZero`, `btOne`, `btAdd`, `btMul`, `btTau`, `btGen`.
   - Exact characteristic-2 & commutative-ring laws proved by induction for ALL `k : ℕ`:
     - `btAdd_comm`, `btAdd_assoc`, `btAdd_zero`, `btAdd_self_zero` (`a + a = 0` at every tower level!),
     - `btMul_zero`, `btMul_one`, `btMul_comm`, `btMul_add_left`, `btMul_add_right`, `btMul_assoc`.
   - Exact **Tower Generator Quadratic Relation**: `X_k^2 = τ_k * X_k + 1` (`btGen_sq_relation`).
   - Exact **Karatsuba 3-Mul Tower Formula** (`btKaratsuba_eq_mul`, `O(N^{log_2 3})` tower muls).
   - Exact **Characteristic-2 Frobenius Endomorphism**: `(a + b)^2 = a^2 + b^2` and
     `(a * b)^2 = a^2 * b^2` (`btFrob_hom`) at EVERY level `k : ℕ`!
2. **Binius Small-Field Multilinear Packing & Zero-Overhead Basis Folding**:
   - **Binius Packed-Fold Commutation Theorem (`binius_packed_fold_commutes_unpack`)**:
     packing `2^m` small-field values per row into `P(hi) = ∑_{lo} f(lo, hi) * β(lo)` and
     folding along `r_hi ∈ L^n` BEFORE unpacking equals folding each bit-slice `lo` individually
     and then recombining with basis `β(lo)` — certifying zero-overhead 1-bit witness commitments!
   - Tensor-split multilinear extension (`binius_mle_tensor_split`).
-/

namespace BiniusTower

open scoped BigOperators

/-! ## Section 1: Recursive Wiedemann Binary Tower BT k = GF(2^{2^k}) -/

/-- Type of elements at level `k` of the Wiedemann binary tower (`2^(2^k)` elements). -/
abbrev BT : ℕ → Type
  | 0 => ZMod 2
  | k + 1 => BT k × BT k

/-- Additive identity `0` at tower level `k`. -/
def btZero : ∀ k : ℕ, BT k
  | 0 => 0
  | k + 1 => (btZero k, btZero k)

/-- Multiplicative identity `1` at tower level `k`. -/
def btOne : ∀ k : ℕ, BT k
  | 0 => 1
  | k + 1 => (btOne k, btZero k)

/-- Tower generator `X_k = (0, 1) ∈ BT (k + 1)`. -/
def btGen (k : ℕ) : BT (k + 1) :=
  (btZero k, btOne k)

/-- Wiedemann tower trace parameter `τ_k ∈ BT k`: `τ_0 = 1`, `τ_{k+1} = X_k = (0, 1)`. -/
def btTau : ∀ k : ℕ, BT k
  | 0 => 1
  | k + 1 => btGen k

/-- Componentwise XOR addition in `BT k`. -/
def btAdd : ∀ k : ℕ, BT k → BT k → BT k
  | 0, a, b => a + b
  | k + 1, (a0, a1), (b0, b1) => (btAdd k a0 b0, btAdd k a1 b1)

/-- Recursive Wiedemann binary-tower multiplication in `BT k` (`X_k^2 = τ_k * X_k + 1`):
    `(a0 + a1*X_k)*(b0 + b1*X_k) = (a0*b0 + a1*b1) + (a0*b1 + a1*b0 + τ_k*(a1*b1))*X_k`. -/
def btMul : ∀ k : ℕ, BT k → BT k → BT k
  | 0, a, b => a * b
  | k + 1, (a0, a1), (b0, b1) =>
    let z0 := btMul k a0 b0
    let z1 := btMul k a1 b1
    let cross := btAdd k (btMul k a0 b1) (btMul k a1 b0)
    (btAdd k z0 z1, btAdd k cross (btMul k (btTau k) z1))

/-- 3-multiplication Karatsuba tower multiplication at level `k + 1`. -/
def btMulKaratsuba (k : ℕ) (a b : BT (k + 1)) : BT (k + 1) :=
  let z0 := btMul k a.1 b.1
  let z1 := btMul k a.2 b.2
  let z2 := btMul k (btAdd k a.1 a.2) (btAdd k b.1 b.2)
  (btAdd k z0 z1, btAdd k (btAdd k (btAdd k z2 z0) z1) (btMul k (btTau k) z1))

/-- Exact characteristic-2 law `a + a = 0` at every tower level `k`. -/
theorem btAdd_self_zero : ∀ (k : ℕ) (a : BT k), btAdd k a a = btZero k
  | 0, a => by
    change a + a = (0 : ZMod 2)
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc a + a = (2 : ZMod 2) * a := by ring
      _ = 0 * a := by rw [h2]
      _ = 0 := zero_mul a
  | k + 1, (a0, a1) => Prod.ext (btAdd_self_zero k a0) (btAdd_self_zero k a1)

/-- Commutativity of `btAdd` at every tower level `k`. -/
theorem btAdd_comm : ∀ (k : ℕ) (a b : BT k), btAdd k a b = btAdd k b a
  | 0, a, b => add_comm a b
  | k + 1, (a0, a1), (b0, b1) => Prod.ext (btAdd_comm k a0 b0) (btAdd_comm k a1 b1)

/-- Associativity of `btAdd` at every tower level `k`. -/
theorem btAdd_assoc : ∀ (k : ℕ) (a b c : BT k),
    btAdd k (btAdd k a b) c = btAdd k a (btAdd k b c)
  | 0, a, b, c => add_assoc a b c
  | k + 1, (a0, a1), (b0, b1), (c0, c1) =>
      Prod.ext (btAdd_assoc k a0 b0 c0) (btAdd_assoc k a1 b1 c1)

/-- Additive identity `0 + a = a` and `a + 0 = a` at every tower level `k`. -/
theorem btAdd_zero : ∀ (k : ℕ) (a : BT k), btAdd k a (btZero k) = a ∧ btAdd k (btZero k) a = a
  | 0, a => ⟨add_zero a, zero_add a⟩
  | k + 1, (a0, a1) =>
      ⟨Prod.ext (btAdd_zero k a0).1 (btAdd_zero k a1).1,
       Prod.ext (btAdd_zero k a0).2 (btAdd_zero k a1).2⟩

/-- Absorbing zero `a * 0 = 0` and `0 * a = 0` at every tower level `k`. -/
theorem btMul_zero : ∀ (k : ℕ) (a : BT k), btMul k a (btZero k) = btZero k ∧ btMul k (btZero k) a = btZero k
  | 0, a => ⟨mul_zero a, zero_mul a⟩
  | k + 1, (a0, a1) => by
    constructor
    · simp only [btMul, btZero, (btMul_zero k a0).1, (btMul_zero k a1).1,
        (btMul_zero k (btTau k)).1, (btAdd_zero k (btZero k)).1]
    · simp only [btMul, btZero, (btMul_zero k a0).2, (btMul_zero k a1).2,
        (btMul_zero k (btTau k)).1, (btAdd_zero k (btZero k)).1]

/-- Multiplicative identity `1 * a = a` and `a * 1 = a` at every tower level `k`. -/
theorem btMul_one : ∀ (k : ℕ) (a : BT k), btMul k (btOne k) a = a ∧ btMul k a (btOne k) = a
  | 0, a => ⟨one_mul a, mul_one a⟩
  | k + 1, (a0, a1) => by
    constructor
    · simp only [btMul, btOne, (btMul_one k a0).1, (btMul_one k a1).1, (btMul_zero k a0).2,
        (btMul_zero k a1).2, (btMul_zero k (btTau k)).1, (btAdd_zero k a0).1, (btAdd_zero k a1).1]
    · simp only [btMul, btOne, (btMul_one k a0).2, (btMul_one k a1).2, (btMul_zero k a0).1,
        (btMul_zero k a1).1, (btMul_zero k (btTau k)).1, (btAdd_zero k a0).1,
        (btAdd_zero k a1).1, (btAdd_zero k a1).2]

/-- Commutativity of `btMul` at every tower level `k`. -/
theorem btMul_comm : ∀ (k : ℕ) (a b : BT k), btMul k a b = btMul k b a
  | 0, a, b => mul_comm a b
  | k + 1, (a0, a1), (b0, b1) => by
    simp only [btMul]
    refine Prod.ext ?_ ?_
    · rw [btMul_comm k a0 b0, btMul_comm k a1 b1]
    · rw [btMul_comm k a0 b1, btMul_comm k a1 b0, btAdd_comm k (btMul k b1 a0) (btMul k b0 a1),
          btMul_comm k a1 b1]

/-- Left distributivity of `btMul` over `btAdd` at every tower level `k`. -/
theorem btMul_add_left : ∀ (k : ℕ) (a b c : BT k),
    btMul k a (btAdd k b c) = btAdd k (btMul k a b) (btMul k a c)
  | 0, a, b, c => mul_add a b c
  | k + 1, (a0, a1), (b0, b1), (c0, c1) => by
    have h4 : ∀ x y z w : BT k,
        btAdd k (btAdd k x y) (btAdd k z w) = btAdd k (btAdd k x z) (btAdd k y w) := by
      intro x y z w
      rw [btAdd_assoc, ← btAdd_assoc k y z w, btAdd_comm k y z, btAdd_assoc k z y w, ← btAdd_assoc]
    simp only [btMul, btAdd]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [btMul_add_left k a0 b0 c0, btMul_add_left k a1 b1 c1, h4]
    · dsimp only
      rw [btMul_add_left k a0 b1 c1, btMul_add_left k a1 b0 c0,
          btMul_add_left k a1 b1 c1, btMul_add_left k (btTau k)]
      rw [h4 (btMul k a0 b1) (btMul k a0 c1) (btMul k a1 b0) (btMul k a1 c0)]
      exact h4 _ _ _ _

/-- Right distributivity of `btMul` over `btAdd` at every tower level `k`. -/
theorem btMul_add_right (k : ℕ) (a b c : BT k) :
    btMul k (btAdd k a b) c = btAdd k (btMul k a c) (btMul k b c) := by
  rw [btMul_comm, btMul_add_left, btMul_comm k c a, btMul_comm k c b]

/-- Package a `CommRing (BT k)` instance from the inductive associativity hypothesis. -/
@[instance_reducible]
def btCommRingOf (k : ℕ)
    (hassoc : ∀ a b c : BT k, btMul k (btMul k a b) c = btMul k a (btMul k b c)) :
    CommRing (BT k) :=
  letI : Zero (BT k) := ⟨btZero k⟩
  letI : Add (BT k) := ⟨btAdd k⟩
  letI : Neg (BT k) := ⟨id⟩
  { add := btAdd k
    zero := btZero k
    neg := id
    mul := btMul k
    one := btOne k
    add_assoc := btAdd_assoc k
    zero_add := fun x => (btAdd_zero k x).2
    add_zero := fun x => (btAdd_zero k x).1
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun x => btAdd_self_zero k x
    add_comm := btAdd_comm k
    mul_assoc := hassoc
    one_mul := fun x => (btMul_one k x).1
    mul_one := fun x => (btMul_one k x).2
    left_distrib := btMul_add_left k
    right_distrib := btMul_add_right k
    zero_mul := fun x => (btMul_zero k x).2
    mul_zero := fun x => (btMul_zero k x).1
    mul_comm := btMul_comm k }

private lemma step_mul_assoc {K : Type*} [CommRing K] (τ a0 a1 b0 b1 c0 c1 : K) :
    ((a0 * b0 + a1 * b1) * c0 + ((a0 * b1 + a1 * b0) + τ * (a1 * b1)) * c1 =
      a0 * (b0 * c0 + b1 * c1) + a1 * ((b0 * c1 + b1 * c0) + τ * (b1 * c1))) ∧
    (((a0 * b0 + a1 * b1) * c1 + ((a0 * b1 + a1 * b0) + τ * (a1 * b1)) * c0) +
        τ * (((a0 * b1 + a1 * b0) + τ * (a1 * b1)) * c1) =
      (a0 * ((b0 * c1 + b1 * c0) + τ * (b1 * c1)) + a1 * (b0 * c0 + b1 * c1)) +
        τ * (a1 * ((b0 * c1 + b1 * c0) + τ * (b1 * c1)))) :=
  ⟨by ring, by ring⟩

/-- **Commutative-Ring Structure on `BT k` (Associativity of Tower Multiplication for ALL `k : ℕ`)**:
    proves `btMul k (btMul k a b) c = btMul k a (btMul k b c)` for every tower level `k : ℕ`. -/
theorem btMul_assoc : ∀ (k : ℕ) (a b c : BT k),
    btMul k (btMul k a b) c = btMul k a (btMul k b c)
  | 0, a, b, c => mul_assoc a b c
  | k + 1, (a0, a1), (b0, b1), (c0, c1) => by
    have h := @step_mul_assoc (BT k) (btCommRingOf k (btMul_assoc k))
      (btTau k) a0 a1 b0 b1 c0 c1
    simp only [btMul]
    exact Prod.ext h.1 h.2

/-- **Wiedemann Generator Relation (`X_k^2 = τ_k * X_k + 1`)**:
    at every tower level `k`, `btGen k * btGen k = (btOne k, btTau k)`. -/
theorem btGen_sq_relation (k : ℕ) :
    btMul (k + 1) (btGen k) (btGen k) = (btOne k, btTau k) := by
  simp only [btMul, btGen, (btMul_zero k (btZero k)).1, (btMul_one k (btOne k)).1,
    (btMul_zero k (btOne k)).1, (btMul_zero k (btOne k)).2,
    (btMul_one k (btTau k)).2, (btAdd_zero k (btOne k)).2,
    (btAdd_zero k (btZero k)).1, (btAdd_zero k (btTau k)).2]

private lemma step_karatsuba {K : Type*} [CommRing K]
    (hchar2 : ∀ x : K, x + x = 0) (τ a0 a1 b0 b1 : K) :
    (((a0 + a1) * (b0 + b1) + a0 * b0) + a1 * b1) + τ * (a1 * b1) =
      (a0 * b1 + a1 * b0) + τ * (a1 * b1) := by
  have h1 : (((a0 + a1) * (b0 + b1) + a0 * b0) + a1 * b1) =
      (a0 * b1 + a1 * b0) + (a0 * b0 + a0 * b0) + (a1 * b1 + a1 * b1) := by ring
  rw [h1, hchar2 (a0 * b0), hchar2 (a1 * b1), add_zero, add_zero]

/-- **Karatsuba 3-Mul Tower Exactness**:
    `btMulKaratsuba k a b = btMul (k + 1) a b` for EVERY level `k : ℕ`. -/
theorem btKaratsuba_eq_mul (k : ℕ) (a b : BT (k + 1)) :
    btMulKaratsuba k a b = btMul (k + 1) a b := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  simp only [btMulKaratsuba, btMul]
  exact Prod.ext rfl (@step_karatsuba (BT k) (btCommRingOf k (btMul_assoc k))
    (btAdd_self_zero k) (btTau k) a0 a1 b0 b1)

private lemma step_frob {K : Type*} [CommRing K]
    (hchar2 : ∀ x : K, x + x = 0) (a b : K) :
    (a + b) * (a + b) = a * a + b * b ∧ (a * b) * (a * b) = (a * a) * (b * b) := by
  refine ⟨?_, by ring⟩
  calc (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by ring
    _ = a * a + 0 + b * b := by rw [hchar2 (a * b)]
    _ = a * a + b * b := by rw [add_zero]

/-- **Characteristic-2 Frobenius Endomorphism (`(a + b)^2 = a^2 + b^2` and `(a * b)^2 = a^2 * b^2`)**
    proved simultaneously for EVERY tower level `k : ℕ`! -/
theorem btFrob_hom (k : ℕ) (a b : BT k) :
    btMul k (btAdd k a b) (btAdd k a b) = btAdd k (btMul k a a) (btMul k b b) ∧
    btMul k (btMul k a b) (btMul k a b) = btMul k (btMul k a a) (btMul k b b) :=
  @step_frob (BT k) (btCommRingOf k (btMul_assoc k)) (btAdd_self_zero k) a b

/-! ## Section 2: Binius Small-Field Multilinear Packing & Zero-Overhead Basis Folding -/

/-- Multilinear equality indicator `eq̃(r, b)` over any commutative ring `L`. -/
def eqPoly {L : Type*} [CommRing L] {n : ℕ} (r : Fin n → L) (b : Fin n → Bool) : L :=
  ∏ i : Fin n, (if b i then r i else 1 - r i)

/-- **Binius Small-Field Packing-Folding Commutation Theorem**:
    given a `2^m × 2^n` small-field witness `f : (Fin m → Bool) → (Fin n → Bool) → L` packed
    into `2^n` big-field elements `packed hi = ∑_{lo} f lo hi * β lo` via tower basis `β`,
    folding the packed elements along `r_hi ∈ L^n` equals packing the individually folded
    small-field bit-slices! -/
theorem binius_packed_fold_commutes_unpack {L : Type*} [CommRing L] {m n : ℕ}
    (f : (Fin m → Bool) → (Fin n → Bool) → L)
    (β : (Fin m → Bool) → L) (r_hi : Fin n → L) :
    ∑ hi : Fin n → Bool, (∑ lo : Fin m → Bool, f lo hi * β lo) * eqPoly r_hi hi =
      ∑ lo : Fin m → Bool, (∑ hi : Fin n → Bool, f lo hi * eqPoly r_hi hi) * β lo := by
  have h1 : ∀ hi : Fin n → Bool,
      (∑ lo : Fin m → Bool, f lo hi * β lo) * eqPoly r_hi hi =
      ∑ lo : Fin m → Bool, f lo hi * eqPoly r_hi hi * β lo := by
    intro hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro lo _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro lo _
  rw [Finset.sum_mul]

/-- **Binius Tensor-Split Multilinear Extension Equivalence**:
    evaluating the `(m + n)`-variable MLE at `(r_lo, r_hi)` factors identically as
    `∑_{lo} (∑_{hi} f lo hi * eq̃(r_hi, hi)) * eq̃(r_lo, lo)`. -/
theorem binius_mle_tensor_split {L : Type*} [CommRing L] {m n : ℕ}
    (f : (Fin m → Bool) → (Fin n → Bool) → L)
    (r_lo : Fin m → L) (r_hi : Fin n → L) :
    ∑ p : (Fin m → Bool) × (Fin n → Bool),
        f p.1 p.2 * (eqPoly r_lo p.1 * eqPoly r_hi p.2) =
      ∑ lo : Fin m → Bool, (∑ hi : Fin n → Bool, f lo hi * eqPoly r_hi hi) * eqPoly r_lo lo := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro lo _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro hi _
  ring

end BiniusTower
