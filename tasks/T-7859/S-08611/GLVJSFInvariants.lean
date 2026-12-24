import Mathlib

/-!
# T-7859 (J0-GLV-Straus.2 / R904): Babai GLV Decomposition, Solinas JSF-1 & NAF Sparsity Bounds

Companion Lean 4 + Mathlib module (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) formalizing the exact algebraic and combinatorial invariants underlying
the secp256k1 2D GLV-JSF-Straus vs 256-bit NAF benchmark:

1. **Babai GLV decomposition congruence (`glv_babai_decomp_mod`)**:
   if `r ∣ a₁ + b₁ * λ` and `r ∣ a₂ + b₂ * λ`, then for any rounding integers `c₁, c₂ : ℤ`,
   `k₁ = k - c₁ * a₁ - c₂ * a₂` and `k₂ = -c₁ * b₁ - c₂ * b₂` satisfy
   `r ∣ k - (k₁ + k₂ * λ)`.
2. **Solinas JSF-1 window sparsity bound (`jsf1_nonzero_bound`)**:
   if every 3 consecutive columns of a signed-digit list contain at least one `(0, 0)` column,
   then `3 * countNonzeroCols cols ≤ 2 * cols.length + 2` (asymptotic joint density ≤ 2/3,
   matching the worst-case JSF-1 bound while mean density is 1/2).
3. **NAF non-adjacency weight bound (`naf_nonzero_bound`)**:
   if no two adjacent digits of a list are both nonzero, then `2 * countNonzero digits ≤ digits.length + 1`.
4. **Signed GLV-Straus reconstruction with sign folding (`glv_signed_straus_reconstruct`)**:
   folding signs of `(k₁, k₂)` into `(±P, ±φ(P))` and running Shamir-Straus on nonnegative
   `(|k₁|, |k₂|)` yields `k • P`.
-/

namespace J0GLVJSFInvariants

/-- Exact Babai GLV decomposition congruence: for any lattice vectors `(a₁, b₁), (a₂, b₂)` in
`ker((x, y) ↦ x + y * λ mod r)` and any integers `c₁, c₂`, the residual
`(k₁, k₂) = (k - c₁*a₁ - c₂*a₂, -c₁*b₁ - c₂*b₂)` satisfies `r ∣ k - (k₁ + k₂ * λ)`. -/
theorem glv_babai_decomp_mod {r a₁ b₁ a₂ b₂ lam k c₁ c₂ : ℤ}
    (hv₁ : r ∣ a₁ + b₁ * lam) (hv₂ : r ∣ a₂ + b₂ * lam) :
    r ∣ k - ((k - c₁ * a₁ - c₂ * a₂) + (-c₁ * b₁ - c₂ * b₂) * lam) := by
  rcases hv₁ with ⟨q₁, hq₁⟩
  rcases hv₂ with ⟨q₂, hq₂⟩
  refine ⟨c₁ * q₁ + c₂ * q₂, ?_⟩
  linear_combination c₁ * hq₁ + c₂ * hq₂

/-- Number of nonzero columns in a 2-row digit list. -/
def countNonzeroCols : List (ℤ × ℤ) → ℕ
  | [] => 0
  | c :: rest => (if c = (0, 0) then 0 else 1) + countNonzeroCols rest

/-- Solinas JSF-1 predicate: every 3 consecutive columns contain at least one `(0, 0)` column. -/
def JSF1 : List (ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | c₁ :: c₂ :: c₃ :: rest =>
    (c₁ = (0, 0) ∨ c₂ = (0, 0) ∨ c₃ = (0, 0)) ∧ JSF1 (c₂ :: c₃ :: rest)

/-- Tail preservation of `JSF1` by 1 step. -/
theorem jsf1_tail : ∀ {c : ℤ × ℤ} {rest : List (ℤ × ℤ)}, JSF1 (c :: rest) → JSF1 rest
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, [_, _], _ => trivial
  | _, _ :: _ :: _ :: _, h => h.2

/-- **Solinas JSF-1 worst-case sparsity bound (`jsf1_nonzero_bound`)**:
any list satisfying `JSF1` has at most `2` nonzero columns in every `3`-column block:
`3 * countNonzeroCols cols ≤ 2 * cols.length + 2`. -/
theorem jsf1_nonzero_bound :
    ∀ cols : List (ℤ × ℤ), JSF1 cols → 3 * countNonzeroCols cols ≤ 2 * cols.length + 2
  | [], _ => by simp [countNonzeroCols]
  | [c₁], _ => by
    simp only [countNonzeroCols, List.length_singleton]
    split_ifs <;> omega
  | [c₁, c₂], _ => by
    simp only [countNonzeroCols, List.length_cons, List.length_nil]
    split_ifs <;> omega
  | c₁ :: c₂ :: c₃ :: rest, h => by
    have hwin : c₁ = (0, 0) ∨ c₂ = (0, 0) ∨ c₃ = (0, 0) := h.1
    have hrest : JSF1 rest := jsf1_tail (jsf1_tail h.2)
    have ih := jsf1_nonzero_bound rest hrest
    simp only [countNonzeroCols, List.length_cons] at ih ⊢
    rcases hwin with rfl | rfl | rfl <;> (simp only [↓reduceIte]; split_ifs <;> omega)

/-- Number of nonzero digits in a 1-row NAF list. -/
def countNonzero : List ℤ → ℕ
  | [] => 0
  | d :: rest => (if d = 0 then 0 else 1) + countNonzero rest

/-- Non-Adjacent Form (NAF) predicate: no two adjacent digits are both nonzero. -/
def IsNAF : List ℤ → Prop
  | [] => True
  | [_] => True
  | d₁ :: d₂ :: rest => (d₁ = 0 ∨ d₂ = 0) ∧ IsNAF (d₂ :: rest)

theorem isNAF_tail : ∀ {d : ℤ} {rest : List ℤ}, IsNAF (d :: rest) → IsNAF rest
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, h => h.2

/-- **NAF non-adjacency weight bound (`naf_nonzero_bound`)**:
any NAF digit list satisfies `2 * countNonzero digits ≤ digits.length + 1`. -/
theorem naf_nonzero_bound :
    ∀ digits : List ℤ, IsNAF digits → 2 * countNonzero digits ≤ digits.length + 1
  | [], _ => by simp [countNonzero]
  | [d₁], _ => by
    simp only [countNonzero, List.length_singleton]
    split_ifs <;> omega
  | d₁ :: d₂ :: rest, h => by
    have ih := naf_nonzero_bound rest (isNAF_tail h.2)
    simp only [countNonzero, List.length_cons] at ih ⊢
    rcases h.1 with rfl | rfl <;> (split_ifs <;> omega)

/-- Sign-folded GLV reconstruction: if `s₁, s₂ ∈ {-1, 1}`, `k₁ = s₁ * a₁`, `k₂ = s₂ * a₂`,
`(r : ℤ) • P = 0`, `φ P = lam • P`, and `(r : ℤ) ∣ k - (k₁ + k₂ * lam)`, then
`a₁ • (s₁ • P) + a₂ • (s₂ • φ P) = k • P`. -/
theorem glv_signed_straus_reconstruct {G : Type*} [AddCommGroup G]
    {r : ℕ} {P : G} (hrP : (r : ℤ) • P = 0)
    (φ : G →+ G) {lam k s₁ s₂ a₁ a₂ : ℤ}
    (hphi : φ P = lam • P)
    (hdecomp : (r : ℤ) ∣ k - (s₁ * a₁ + (s₂ * a₂) * lam)) :
    a₁ • (s₁ • P) + a₂ • (s₂ • φ P) = k • P := by
  rcases hdecomp with ⟨q, hq⟩
  have hk : k = s₁ * a₁ + (s₂ * a₂) * lam + q * (r : ℤ) := by linarith
  have h1 : a₁ • (s₁ • P) = (s₁ * a₁) • P := by rw [← mul_zsmul, mul_comm]
  have h2 : a₂ • (s₂ • φ P) = ((s₂ * a₂) * lam) • P := by
    rw [hphi, ← mul_zsmul, ← mul_zsmul]
    congr 1
    ring
  have hqr : (q * (r : ℤ)) • P = 0 := by rw [mul_zsmul, hrP, smul_zero]
  rw [h1, h2, hk, add_zsmul, add_zsmul, hqr, add_zero]

end J0GLVJSFInvariants
