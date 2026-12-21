import Mathlib

/-!
# Miller-Rabin (1980) Strong Probable-Prime Soundness, Sylvester-Hadamard `2^k × 2^k` Orthogonality,
# & Gilbert-Varshamov (1952) Sphere-Covering Lower Bound in Lean 4 + Mathlib

Self-contained machine-checked formalization of three landmark theorems across primality testing,
orthogonal transforms, and coding theory:

1. **Miller-Rabin (Miller 1976 / Rabin 1980) Composite-Witness Soundness**:
   - **Full Miller-Rabin Witness Soundness (`miller_rabin_composite_soundness`)**:
     for ANY odd integer `n` with `n - 1 = d * 2 ^ s` and ANY nonzero witness `a : ZMod n`:
     if `Nat.Prime n`, then EITHER `a ^ d = 1` OR `∃ r < s, a ^ (d * 2 ^ r) = -1`!
     Equivalently, if `a ^ d ≠ 1` AND `∀ r < s, a ^ (d * 2 ^ r) ≠ -1` (with `a ≠ 0`), then
     **`¬ Nat.Prime n`** (exact composite certificate)!

2. **Sylvester-Hadamard `2^k × 2^k` Orthogonality & Walsh-Hadamard Transform Involution**:
   - **Arbitrary-Dimension Hadamard Orthogonality (`sylvester_hadamard_orthogonality`)**:
     defining `walshEntry x y = ∏ i : Fin k, if x i && y i then (-1 : ℤ) else 1`:
     **`∑ z : Fin k → Bool, walshEntry x z * walshEntry y z = if x = y then (2 : ℤ) ^ k else 0`**!
   - **Walsh-Hadamard Transform Involution (`walsh_hadamard_involution`)**:
     applying `wht f x = ∑ y, walshEntry x y * f y` twice recovers **`wht (wht f) x = (2 : ℤ) ^ k * f x`**!

3. **Gilbert-Varshamov (1952 / 1957) Greedy Covering Lower Bound**:
   - **Maximal-Code Covering Bound (`gilbert_varshamov_bound`)**:
     for ANY maximal code `C : Finset (Fin n → α)` of minimum distance `d` (every word in
     `Fin n → α` lies within Hamming distance `d - 1` of some `c ∈ C`),
     **`(Fintype.card α) ^ n ≤ ∑ c ∈ C, (gvBall c (d - 1)).card`** (and `(Fintype.card α) ^ n ≤ C.card * V`
     when every radius-`(d - 1)` ball has volume `≤ V`)!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace MillerRabinHadamardGV

/-! ### Section 1: Miller-Rabin (1980) Composite-Witness Soundness -/

private lemma field_pow2_dichotomy {F : Type*} [Field F] (a : F) (d : ℕ) :
    ∀ k : ℕ, a ^ (d * 2 ^ k) = 1 → a ^ d = 1 ∨ ∃ r < k, a ^ (d * 2 ^ r) = -1
  | 0, h => Or.inl (by simpa using h)
  | k + 1, h => by
      have hsq : (a ^ (d * 2 ^ k)) ^ 2 = 1 := by
        rw [← pow_mul, mul_assoc, ← pow_succ]
        exact h
      rcases sq_eq_one_iff.mp hsq with hpos | hneg
      · rcases field_pow2_dichotomy a d k hpos with hd | ⟨r, hr, hrm⟩
        · exact Or.inl hd
        · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hrm⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hneg⟩

/-- **Miller-Rabin (1980) Strong Probable-Prime Theorem**:
    for any prime `p` with `p - 1 = d * 2 ^ s` and any nonzero `a : ZMod p`,
    either `a ^ d = 1` or `∃ r < s, a ^ (d * 2 ^ r) = -1`! -/
theorem miller_rabin_prime_passes (p d s : ℕ) (hp : Nat.Prime p)
    (hdecomp : p - 1 = d * 2 ^ s) (a : ZMod p) (ha : a ≠ 0) :
    a ^ d = 1 ∨ ∃ r < s, a ^ (d * 2 ^ r) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfermat : a ^ (d * 2 ^ s) = 1 := by
    rw [← hdecomp]
    exact ZMod.pow_card_sub_one_eq_one ha
  exact field_pow2_dichotomy a d s hfermat

/-- **Miller-Rabin Composite-Witness Soundness**:
    if `n - 1 = d * 2 ^ s` and some nonzero `a : ZMod n` satisfies `a ^ d ≠ 1` and
    `∀ r < s, a ^ (d * 2 ^ r) ≠ -1`, then **`¬ Nat.Prime n`**! -/
theorem miller_rabin_composite_soundness (n d s : ℕ) (hdecomp : n - 1 = d * 2 ^ s)
    (a : ZMod n) (ha : a ≠ 0) (hd : a ^ d ≠ 1) (hr : ∀ r < s, a ^ (d * 2 ^ r) ≠ -1) :
    ¬ Nat.Prime n := by
  intro hprime
  rcases miller_rabin_prime_passes n d s hprime hdecomp a ha with h1 | ⟨r, hlt, hm1⟩
  · exact hd h1
  · exact hr r hlt hm1

/-! ### Section 2: Sylvester-Hadamard `2^k × 2^k` Orthogonality & WHT Involution -/

/-- Entry `(x, y)` of the `2^k × 2^k` Sylvester-Hadamard matrix: `(-1)^(x · y)`. -/
def walshEntry {k : ℕ} (x y : Fin k → Bool) : ℤ :=
  ∏ i : Fin k, if x i && y i then (-1 : ℤ) else 1

/-- Unnormalized Walsh-Hadamard Transform `(wht f) x = ∑ y, H_{x, y} * f y`. -/
def wht {k : ℕ} (f : (Fin k → Bool) → ℤ) (x : Fin k → Bool) : ℤ :=
  ∑ y : Fin k → Bool, walshEntry x y * f y

/-- **Arbitrary-Dimension Sylvester-Hadamard Orthogonality (`H_k * H_k^T = 2^k * I`)**:
    for ALL `k : ℕ` and ALL `x, y : Fin k → Bool`,
    **`∑ z : Fin k → Bool, walshEntry x z * walshEntry y z = if x = y then (2 : ℤ) ^ k else 0`**! -/
theorem sylvester_hadamard_orthogonality {k : ℕ} (x y : Fin k → Bool) :
    (∑ z : Fin k → Bool, walshEntry x z * walshEntry y z) = if x = y then (2 : ℤ) ^ k else 0 := by
  have hterm : ∀ z : Fin k → Bool,
      walshEntry x z * walshEntry y z =
        ∏ i : Fin k, if (xor (x i) (y i)) && z i then (-1 : ℤ) else 1 := by
    intro z
    unfold walshEntry
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> cases z i <;> rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) => if (xor (x i) (y i)) && b then (-1 : ℤ) else 1)]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Bool.xor_self, Bool.false_and]
    have hfac : ∀ i : Fin k, (∑ _b : Bool, (1 : ℤ)) = 2 := fun _ => by decide
    simp [hfac]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall
      apply hxy
      funext i
      by_contra hi
      exact hall ⟨i, hi⟩
    rcases hex with ⟨i0, hi0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    cases hx : x i0 <;> cases hy : y i0
    · exact absurd (hx.trans hy.symm) hi0
    · decide
    · decide
    · exact absurd (hx.trans hy.symm) hi0

/-- **Walsh-Hadamard Transform Exact Involution (`WHT (WHT f) = 2^k * f`)**:
    for ALL `k : ℕ`, ALL `f : (Fin k → Bool) → ℤ`, and ALL `x : Fin k → Bool`,
    **`wht (wht f) x = (2 : ℤ) ^ k * f x`**! -/
theorem walsh_hadamard_involution {k : ℕ} (f : (Fin k → Bool) → ℤ) (x : Fin k → Bool) :
    wht (wht f) x = (2 : ℤ) ^ k * f x := by
  unfold wht
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ z : Fin k → Bool,
      (∑ y : Fin k → Bool, walshEntry x y * (walshEntry y z * f z)) =
        (if x = z then (2 : ℤ) ^ k else 0) * f z := by
    intro z
    have hsym : ∀ y : Fin k → Bool, walshEntry y z = walshEntry z y := by
      intro y; unfold walshEntry
      refine Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]
    have hre : ∀ y : Fin k → Bool,
        walshEntry x y * (walshEntry y z * f z) = (walshEntry x y * walshEntry z y) * f z := by
      intro y; rw [hsym y, mul_assoc]
    simp_rw [hre, ← Finset.sum_mul, sylvester_hadamard_orthogonality x z]
  simp_rw [hinner]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx; simp [Ne.symm hzx]
  · intro hnot; exact absurd (Finset.mem_univ x) hnot

/-! ### Section 3: Gilbert-Varshamov (1952 / 1957) Greedy Covering Lower Bound -/

/-- Hamming ball of radius `r` around `c : Fin n → α`. -/
def gvBall {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (c : Fin n → α) (r : ℕ) :
    Finset (Fin n → α) :=
  Finset.univ.filter (fun x => (Finset.univ.filter (fun i : Fin n => c i ≠ x i)).card ≤ r)

/-- **Gilbert-Varshamov (1952 / 1957) Greedy Maximal-Code Covering Lower Bound**:
    if `C : Finset (Fin n → α)` is a maximal code of minimum distance `d` (so every word
    `x : Fin n → α` lies within Hamming distance `d - 1` of some `c ∈ C`), then:
    1. **`(Fintype.card α) ^ n ≤ ∑ c ∈ C, (gvBall c (d - 1)).card`**, AND
    2. if every radius-`(d - 1)` ball has size `≤ V`, then **`(Fintype.card α) ^ n ≤ C.card * V`**! -/
theorem gilbert_varshamov_bound {α : Type*} [Fintype α] [DecidableEq α] {n d V : ℕ}
    (C : Finset (Fin n → α))
    (hmax : ∀ x : Fin n → α, ∃ c ∈ C, x ∈ gvBall c (d - 1))
    (hvol : ∀ c ∈ C, (gvBall c (d - 1)).card ≤ V) :
    (Fintype.card α) ^ n ≤ (∑ c ∈ C, (gvBall c (d - 1)).card) ∧
    (Fintype.card α) ^ n ≤ C.card * V := by
  have hcov : (Finset.univ : Finset (Fin n → α)) ⊆ C.biUnion (fun c => gvBall c (d - 1)) := by
    intro x _
    rcases hmax x with ⟨c, hc, hx⟩
    exact Finset.mem_biUnion.mpr ⟨c, hc, hx⟩
  have hsum : (Fintype.card α) ^ n ≤ ∑ c ∈ C, (gvBall c (d - 1)).card := by
    calc (Fintype.card α) ^ n
        = (Finset.univ : Finset (Fin n → α)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      _ ≤ (C.biUnion (fun c => gvBall c (d - 1))).card := Finset.card_le_card hcov
      _ ≤ ∑ c ∈ C, (gvBall c (d - 1)).card := Finset.card_biUnion_le
  have hmul : (∑ c ∈ C, (gvBall c (d - 1)).card) ≤ C.card * V := by
    calc (∑ c ∈ C, (gvBall c (d - 1)).card)
        ≤ ∑ _c ∈ C, V := Finset.sum_le_sum hvol
      _ = C.card * V := by rw [Finset.sum_const, smul_eq_mul]
  exact ⟨hsum, le_trans hsum hmul⟩

end MillerRabinHadamardGV
