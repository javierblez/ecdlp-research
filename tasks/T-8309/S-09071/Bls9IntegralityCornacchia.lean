import Mathlib.Tactic

/-!
# T-8309 companion: k = 9 j = 0 (BLS9) integrality 3 * r_9(u) = x^6 + x^3 + 1 and Cornacchia CM norm

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R399J0`.

Proves `ECDLP.R399J0.H1`: for `x = 3 * u + 1` and integral BLS9 polynomials
  `bls9R u = 243*u^6 + 486*u^5 + 405*u^4 + 189*u^3 + 54*u^2 + 9*u + 1`,
  `bls9T u = x + 1`,
  `bls9P u = 9 * u^2 * bls9R u + x`,
both `3 * bls9R u = x^6 + x^3 + 1` and
`4 * bls9P u - bls9T u^2 = 3 * (u * (2 * x^3 + 1))^2` hold identically for all
`u : ℤ`.

Companion theorems prove the exact curve group order factorization
`bls9P u + 1 - bls9T u = 9 * u^2 * bls9R u`, embedding-degree-9 divisibility
`bls9R u ∣ (bls9P u ^ 6 + bls9P u ^ 3 + 1)` and `bls9R u ∣ (bls9P u ^ 9 - 1)`,
ordinary CM congruence `bls9P u % 3 = 1`, and universal cofactor coprimality
`IsCoprime (bls9R u) (9 * u ^ 2)`.
-/

namespace ECDLP.R399J0

/-- BLS9 seed parameter `x(u) = 3*u + 1`. -/
def bls9X (u : ℤ) : ℤ := 3 * u + 1

/-- BLS9 integral subgroup-order polynomial `r_9(u) = (x^6 + x^3 + 1) / 3`. -/
def bls9R (u : ℤ) : ℤ :=
  243 * u ^ 6 + 486 * u ^ 5 + 405 * u ^ 4 + 189 * u ^ 3 + 54 * u ^ 2 + 9 * u + 1

/-- BLS9 Frobenius trace polynomial `t_9(u) = x + 1`. -/
def bls9T (u : ℤ) : ℤ := bls9X u + 1

/-- BLS9 Cornacchia CM `y`-polynomial `y_9(u) = u * (2 * x^3 + 1)`. -/
def bls9Y (u : ℤ) : ℤ := u * (2 * (bls9X u) ^ 3 + 1)

/-- BLS9 base-field prime polynomial `p_9(u) = 9 * u^2 * r_9(u) + x`. -/
def bls9P (u : ℤ) : ℤ := 9 * u ^ 2 * bls9R u + bls9X u

/-- **T-8309 target theorem `ECDLP.R399J0.H1`**: exact BLS9 integrality
`3 * r_9(u) = x^6 + x^3 + 1` and Cornacchia `D = 3` CM norm identity
`4 * p_9(u) - t_9(u)^2 = 3 * (u * (2 * x^3 + 1))^2` for all `u : ℤ`. -/
theorem H1 (u : ℤ) :
    let x : ℤ := 3 * u + 1
    3 * bls9R u = x ^ 6 + x ^ 3 + 1 ∧
    4 * bls9P u - bls9T u ^ 2 = 3 * (u * (2 * x ^ 3 + 1)) ^ 2 := by
  intro x
  dsimp only [x, bls9R, bls9P, bls9T, bls9X]
  constructor <;> ring

/-- Exact BLS9 group-order factorization `p_9(u) + 1 - t_9(u) = 9 * u^2 * r_9(u)`. -/
theorem bls9_group_order (u : ℤ) :
    bls9P u + 1 - bls9T u = 9 * u ^ 2 * bls9R u ∧
    bls9R u ∣ (bls9P u + 1 - bls9T u) := by
  have heq : bls9P u + 1 - bls9T u = 9 * u ^ 2 * bls9R u := by
    dsimp only [bls9P, bls9T, bls9X]
    ring
  exact ⟨heq, ⟨9 * u ^ 2, by linarith⟩⟩

/-- Embedding-degree-9 cyclotomic divisibility: `r_9(u) ∣ Phi_9(p_9(u))` and
`r_9(u) ∣ (p_9(u)^9 - 1)`. -/
theorem bls9_embedding_degree_9 (u : ℤ) :
    bls9R u ∣ (bls9P u ^ 6 + bls9P u ^ 3 + 1) ∧
    bls9R u ∣ (bls9P u ^ 9 - 1) := by
  have hmod : bls9P u ≡ bls9X u [ZMOD bls9R u] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-9 * u ^ 2, ?_⟩
    dsimp only [bls9P]
    ring
  have hphi : bls9P u ^ 6 + bls9P u ^ 3 + 1 ≡
      bls9X u ^ 6 + bls9X u ^ 3 + 1 [ZMOD bls9R u] :=
    ((hmod.pow 6).add (hmod.pow 3)).add (Int.ModEq.refl 1)
  have hzero : bls9X u ^ 6 + bls9X u ^ 3 + 1 ≡ 0 [ZMOD bls9R u] := by
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨3, ?_⟩
    have h1 := (H1 u).1
    dsimp only [bls9X]
    linarith
  have hdvd_phi : bls9R u ∣ (bls9P u ^ 6 + bls9P u ^ 3 + 1) :=
    Int.modEq_zero_iff_dvd.mp (hphi.trans hzero)
  refine ⟨hdvd_phi, ?_⟩
  rcases hdvd_phi with ⟨q, hq⟩
  refine ⟨(bls9P u ^ 3 - 1) * q, ?_⟩
  linear_combination (bls9P u ^ 3 - 1) * hq

/-- Ordinary CM congruence: `p_9(u) ≡ 1 (mod 3)` for every `u : ℤ`. -/
theorem bls9_p_mod_3 (u : ℤ) : bls9P u % 3 = 1 := by
  have h : bls9P u = 1 + 3 * (3 * u ^ 2 * bls9R u + u) := by
    dsimp only [bls9P, bls9X]
    ring
  omega

/-- Universal cofactor coprimality: `IsCoprime (bls9R u) (9 * u^2)` for all `u : ℤ`. -/
theorem bls9_cofactor_coprime (u : ℤ) : IsCoprime (bls9R u) (9 * u ^ 2) := by
  have h3 : IsCoprime (bls9R u) 3 := by
    refine ⟨1, -(81 * u ^ 6 + 162 * u ^ 5 + 135 * u ^ 4 + 63 * u ^ 3 + 18 * u ^ 2 + 3 * u), ?_⟩
    dsimp only [bls9R]
    ring
  have hu : IsCoprime (bls9R u) u := by
    refine ⟨1, -(243 * u ^ 5 + 486 * u ^ 4 + 405 * u ^ 3 + 189 * u ^ 2 + 54 * u + 9), ?_⟩
    dsimp only [bls9R]
    ring
  have h9 : IsCoprime (bls9R u) (3 ^ 2) := h3.pow_right
  have hu2 : IsCoprime (bls9R u) (u ^ 2) := hu.pow_right
  have hmul : IsCoprime (bls9R u) (3 ^ 2 * u ^ 2) := h9.mul_right hu2
  simpa [show (3 : ℤ) ^ 2 = 9 by norm_num] using hmul

end ECDLP.R399J0
