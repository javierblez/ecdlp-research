import Mathlib

/-!
# T-7861 (Mont-BatchInv.1 / R987): Montgomery Batch Inversion, Modular Inverse Uniqueness, and Affine-Projective Crossover

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving:

1. **Pairwise and `n`-element Montgomery batch inversion**:
   - `mont_inv_pair`: for nonzero `a, b : F`, `t = (a * b)⁻¹` satisfies `t * b = a⁻¹` and `t * a = b⁻¹`.
   - `montAux`, `montBatchInv`: exact 2-pass Montgomery batch inversion using a single field
     inversion at the base of the prefix pass and `3(n - 1)` multiplications.
   - `montAux_spec`, `montBatchInv_eq_map_inv`, `mont_inv_list_elem`: for any list `xs : List F`
     of nonzero field elements and `i < xs.length`, `xs[i] * (montBatchInv xs)[i] = 1` and
     `(montBatchInv xs)[i] = (xs[i])⁻¹`.
   - `mont_prefix_suffix_elem`: equivalence with the explicit prefix-suffix product formula
     `(xs.take i).prod * (xs.drop (i + 1)).prod * xs.prod⁻¹ = (xs[i])⁻¹`.
2. **Modular inverse uniqueness**:
   - `mod_inv_unique`: for all `p x u₁ u₂ : ℤ`, `p ∣ (x * u₁ - 1) → p ∣ (x * u₂ - 1) → p ∣ (u₁ - u₂)`.
   - `mod_inv_unique_nat` & `zmod_inv_unique`: natural-modulus and `ZMod p` specializations.
3. **Exact cost model and affine-vs-projective crossover**:
   - `mont_batch_strictly_cheaper`: for `n ≥ 2` and `3 * M < I`, `I + 3 * (n - 1) * M < n * I`.
   - `mont_affine_beats_projective`: for `n ≥ 1`, batched affine addition (`I + 3*(n-1)*M + 2*n*M`)
     strictly beats `12 * n * M` Jacobian addition iff `I < (7 * n + 3) * M`.
   - `mont_affine_beats_projective_with_sqr`: companion `3 M`-per-add bound `I < (6 * n + 3) * M`.
-/

namespace MontBatchInv

section BatchInversion

/-- **Pairwise Montgomery inversion (`mont_inv_pair`)**:
with a single inversion `t = (a * b)⁻¹`, both `a⁻¹ = t * b` and `b⁻¹ = t * a` are recovered. -/
theorem mont_inv_pair {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ * b = a⁻¹ ∧ (a * b)⁻¹ * a = b⁻¹ ∧
      a * ((a * b)⁻¹ * b) = 1 ∧ b * ((a * b)⁻¹ * a) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- Two-pass recursive Montgomery batch inversion carrying the running prefix product `pref`.
Performs exactly one field inversion (at `[]`) and multiplies on the forward and backward sweeps. -/
def montAux {F : Type*} [Field F] (pref : F) : List F → F × List F
  | [] => (pref⁻¹, [])
  | x :: rest =>
    let res := montAux (pref * x) rest
    (res.1 * x, (pref * res.1) :: res.2)

/-- `n`-element Montgomery batch inversion on `xs : List F`. -/
def montBatchInv {F : Type*} [Field F] (xs : List F) : List F :=
  (montAux 1 xs).2

/-- Length preservation of `montAux`. -/
theorem montAux_length {F : Type*} [Field F] :
    ∀ (xs : List F) (pref : F), (montAux pref xs).2.length = xs.length
  | [], _ => rfl
  | x :: rest, pref => by
    simp [montAux, montAux_length rest (pref * x)]

/-- Length preservation of `montBatchInv`. -/
theorem montBatchInv_length {F : Type*} [Field F] (xs : List F) :
    (montBatchInv xs).length = xs.length :=
  montAux_length xs 1

/-- Core inductive invariant of `montAux`: when `pref ≠ 0` and every `x ∈ xs` is nonzero,
`montAux pref xs = (pref⁻¹, xs.map Inv.inv)`. -/
theorem montAux_spec {F : Type*} [Field F] :
    ∀ (xs : List F) (pref : F),
      pref ≠ 0 → (∀ x ∈ xs, x ≠ 0) →
      montAux pref xs = (pref⁻¹, xs.map Inv.inv)
  | [], pref, _, _ => rfl
  | x :: rest, pref, hpref, hxs => by
    have hx : x ≠ 0 := hxs x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, y ≠ 0 := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hpx : pref * x ≠ 0 := mul_ne_zero hpref hx
    have ih := montAux_spec rest (pref * x) hpx hrest
    simp only [montAux, ih, List.map_cons]
    refine Prod.ext ?_ ?_
    · field_simp
    · congr 1
      field_simp

/-- Full-list correctness: `montBatchInv xs = xs.map Inv.inv` whenever all elements are nonzero. -/
theorem montBatchInv_eq_map_inv {F : Type*} [Field F] (xs : List F)
    (hxs : ∀ x ∈ xs, x ≠ 0) :
    montBatchInv xs = xs.map Inv.inv := by
  unfold montBatchInv
  rw [montAux_spec xs 1 one_ne_zero hxs]

/-- **Elementwise `n`-element Montgomery batch inversion correctness (`mont_inv_list_elem`)**:
for any list `xs : List F` of nonzero elements and any valid index `i < xs.length`,
`(montBatchInv xs)[i] = (xs[i])⁻¹` and `xs[i] * (montBatchInv xs)[i] = 1`. -/
theorem mont_inv_list_elem {F : Type*} [Field F] (xs : List F)
    (hxs : ∀ x ∈ xs, x ≠ 0) (i : ℕ) (hi : i < xs.length) :
    (montBatchInv xs)[i]'(by rw [montBatchInv_length]; exact hi) = (xs[i]'hi)⁻¹ ∧
      (xs[i]'hi) * (montBatchInv xs)[i]'(by rw [montBatchInv_length]; exact hi) = 1 := by
  have heq : montBatchInv xs = xs.map Inv.inv := montBatchInv_eq_map_inv xs hxs
  have hval : (montBatchInv xs)[i]'(by rw [montBatchInv_length]; exact hi) = (xs[i]'hi)⁻¹ := by
    simp [heq]
  have hne : xs[i]'hi ≠ 0 := hxs (xs[i]'hi) (List.getElem_mem hi)
  exact ⟨hval, by rw [hval, mul_inv_cancel₀ hne]⟩

/-- Prefix-suffix product decomposition of a list around index `i`:
`(xs.take i).prod * xs[i] * (xs.drop (i + 1)).prod = xs.prod`. -/
theorem list_prod_take_elem_drop {F : Type*} [CommMonoid F] :
    ∀ (xs : List F) (i : ℕ) (hi : i < xs.length),
      (xs.take i).prod * xs[i]'hi * (xs.drop (i + 1)).prod = xs.prod
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: rest, 0, _ => by
    simp
  | x :: rest, i + 1, hi => by
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have ih := list_prod_take_elem_drop rest i hi'
    simp only [List.take_succ_cons, List.prod_cons, List.getElem_cons_succ,
      List.drop_succ_cons]
    calc
      x * (rest.take i).prod * rest[i]'hi' * (rest.drop (i + 1)).prod
          = x * ((rest.take i).prod * rest[i]'hi' * (rest.drop (i + 1)).prod) := by
            simp [mul_assoc]
      _ = x * rest.prod := by rw [ih]

/-- Explicit prefix-suffix product Montgomery formula:
`(xs.take i).prod * (xs.drop (i + 1)).prod * xs.prod⁻¹ = (xs[i])⁻¹`. -/
theorem mont_prefix_suffix_elem {F : Type*} [Field F] (xs : List F)
    (hxs : ∀ x ∈ xs, x ≠ 0) (i : ℕ) (hi : i < xs.length) :
    (xs.take i).prod * (xs.drop (i + 1)).prod * xs.prod⁻¹ = (xs[i]'hi)⁻¹ := by
  have hprod_ne : xs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hxs 0 h0 rfl)
  have hxi_ne : xs[i]'hi ≠ 0 := hxs (xs[i]'hi) (List.getElem_mem hi)
  have hsplit := list_prod_take_elem_drop xs i hi
  rw [← hsplit] at hprod_ne ⊢
  have hps_ne : (xs.take i).prod * (xs.drop (i + 1)).prod ≠ 0 := by
    intro h0
    apply hprod_ne
    calc
      (xs.take i).prod * xs[i]'hi * (xs.drop (i + 1)).prod
          = ((xs.take i).prod * (xs.drop (i + 1)).prod) * xs[i]'hi := by ring
      _ = 0 := by rw [h0, zero_mul]
  field_simp
  exact div_self hps_ne

end BatchInversion

section ModularInverseUniqueness

/-- **Uniqueness of modular inverses (`mod_inv_unique`)**:
for any integers `p, x, u₁, u₂ : ℤ` (not even requiring `p` prime),
if `p ∣ (x * u₁ - 1)` and `p ∣ (x * u₂ - 1)`, then `p ∣ (u₁ - u₂)`. -/
theorem mod_inv_unique {p x u₁ u₂ : ℤ}
    (h₁ : p ∣ x * u₁ - 1) (h₂ : p ∣ x * u₂ - 1) :
    p ∣ u₁ - u₂ := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  refine ⟨k₁ * u₂ - k₂ * u₁, ?_⟩
  linear_combination u₂ * hk₁ - u₁ * hk₂

/-- Natural-modulus form of modular inverse uniqueness:
`(p : ℤ) ∣ (x * u₁ - 1)` and `(p : ℤ) ∣ (x * u₂ - 1)` imply `(p : ℤ) ∣ (u₁ - u₂)`. -/
theorem mod_inv_unique_nat {p : ℕ} {x u₁ u₂ : ℤ}
    (h₁ : (p : ℤ) ∣ x * u₁ - 1) (h₂ : (p : ℤ) ∣ x * u₂ - 1) :
    (p : ℤ) ∣ u₁ - u₂ :=
  mod_inv_unique h₁ h₂

/-- `ZMod p` form of modular inverse uniqueness: `x * u₁ = 1` and `x * u₂ = 1` imply `u₁ = u₂`. -/
theorem zmod_inv_unique {p : ℕ} {x u₁ u₂ : ZMod p}
    (h₁ : x * u₁ = 1) (h₂ : x * u₂ = 1) :
    u₁ = u₂ := by
  calc
    u₁ = 1 * u₁ := (one_mul u₁).symm
    _ = (u₂ * x) * u₁ := by rw [mul_comm u₂ x, h₂]
    _ = u₂ * (x * u₁) := mul_assoc u₂ x u₁
    _ = u₂ * 1 := by rw [h₁]
    _ = u₂ := mul_one u₂

end ModularInverseUniqueness

section CostAndCrossover

/-- Montgomery batch inversion cost in field operations: `1 I + 3(n - 1) M`. -/
def montBatchCost (n I M : ℕ) : ℕ :=
  I + 3 * (n - 1) * M

/-- **Strict cost reduction (`mont_batch_strictly_cheaper`)**:
for any batch size `n ≥ 2` and field inversion-to-multiplication ratio satisfying `3 * M < I`,
Montgomery batch inversion `I + 3 * (n - 1) * M` is strictly cheaper than `n` separate inversions `n * I`. -/
theorem mont_batch_strictly_cheaper {n I M : ℕ} (hn : 2 ≤ n) (hIM : 3 * M < I) :
    I + 3 * (n - 1) * M < n * I := by
  have h1 : n = (n - 1) + 1 := by omega
  have hpos : 0 < n - 1 := by omega
  have hmul : (n - 1) * (3 * M) < (n - 1) * I := Nat.mul_lt_mul_of_pos_left hIM hpos
  have hlhs : 3 * (n - 1) * M = (n - 1) * (3 * M) := by ring
  have hrhs : n * I = I + (n - 1) * I := by
    conv_lhs => rw [h1]
    ring
  rw [hlhs, hrhs]
  omega

/-- **Exact affine-vs-projective crossover (`mont_affine_beats_projective`)**:
for `n ≥ 1` parallel elliptic-curve additions, batched affine addition costing
`(I + 3*(n - 1)*M) + 2*n*M` strictly beats Jacobian addition costing `12*n*M`
if and only if `I < (7 * n + 3) * M`. -/
theorem mont_affine_beats_projective {n I M : ℕ} (hn : 1 ≤ n) :
    I + 3 * (n - 1) * M + 2 * n * M < 12 * n * M ↔ I < (7 * n + 3) * M := by
  have hsub : 3 * (n - 1) * M + 3 * M = 3 * n * M := by
    have h1 : (n - 1) + 1 = n := by omega
    calc
      3 * (n - 1) * M + 3 * M = 3 * ((n - 1) + 1) * M := by ring
      _ = 3 * n * M := by rw [h1]
  have hsum : 3 * (n - 1) * M + 2 * n * M + (7 * n + 3) * M = 12 * n * M := by
    linarith [hsub]
  omega

/-- Companion crossover when counting the squaring in affine addition as `1 M` (`3 M` per add):
`(I + 3*(n - 1)*M) + 3*n*M < 12*n*M ↔ I < (6 * n + 3) * M`. -/
theorem mont_affine_beats_projective_with_sqr {n I M : ℕ} (hn : 1 ≤ n) :
    I + 3 * (n - 1) * M + 3 * n * M < 12 * n * M ↔ I < (6 * n + 3) * M := by
  have hsub : 3 * (n - 1) * M + 3 * M = 3 * n * M := by
    have h1 : (n - 1) + 1 = n := by omega
    calc
      3 * (n - 1) * M + 3 * M = 3 * ((n - 1) + 1) * M := by ring
      _ = 3 * n * M := by rw [h1]
  have hsum : 3 * (n - 1) * M + 3 * n * M + (6 * n + 3) * M = 12 * n * M := by
    linarith [hsub]
  omega

end CostAndCrossover

end MontBatchInv
