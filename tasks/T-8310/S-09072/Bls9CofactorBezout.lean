import Mathlib.Tactic

/-!
# T-8310 companion: BLS9 G_1 cofactor 9*u^2 and Bézout coprimality gcd(r_9(u), u) = 1

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R399J0`.

Proves `ECDLP.R399J0.H2`: for the BLS9 family (`x = 3*u + 1`),
  1. `bls9P u + 1 - bls9T u = 9 * u^2 * bls9R u`,
  2. Explicit Bézout identity
     `bls9R u - (243*u^5 + 486*u^4 + 405*u^3 + 189*u^2 + 54*u + 9) * u = 1`,
     certifying `IsCoprime (bls9R u) u`.

Companion theorems prove `IsCoprime (bls9R u) 3`, full cofactor coprimality
`IsCoprime (bls9R u) (9 * u^2)`, and group-level `G_1` cofactor clearing and
trivial intersection `G_1 ∩ E[9*u^2] = {0}` in any `AddCommGroup G`.
-/

namespace ECDLP.R399J0

/-- BLS9 seed parameter `x(u) = 3*u + 1`. -/
def bls9X (u : ℤ) : ℤ := 3 * u + 1

/-- BLS9 integral prime-order subgroup polynomial `r_9(u) = (x^6 + x^3 + 1) / 3`. -/
def bls9R (u : ℤ) : ℤ :=
  243 * u ^ 6 + 486 * u ^ 5 + 405 * u ^ 4 + 189 * u ^ 3 + 54 * u ^ 2 + 9 * u + 1

/-- BLS9 Frobenius trace polynomial `t_9(u) = x + 1`. -/
def bls9T (u : ℤ) : ℤ := bls9X u + 1

/-- BLS9 base-field prime polynomial `p_9(u) = 9 * u^2 * r_9(u) + x`. -/
def bls9P (u : ℤ) : ℤ := 9 * u ^ 2 * bls9R u + bls9X u

/-- Explicit Bézout quotient polynomial `(r_9(u) - 1) / u`. -/
def bls9Q (u : ℤ) : ℤ :=
  243 * u ^ 5 + 486 * u ^ 4 + 405 * u ^ 3 + 189 * u ^ 2 + 54 * u + 9

/-- **T-8310 target theorem `ECDLP.R399J0.H2`**: exact BLS9 `G_1` cofactor
factorization `p_9(u) + 1 - t_9(u) = 9 * u^2 * r_9(u)` and explicit Bézout
identity `r_9(u) - Q(u) * u = 1` proving `IsCoprime (bls9R u) u`. -/
theorem H2 (u : ℤ) :
    bls9P u + 1 - bls9T u = 9 * u ^ 2 * bls9R u ∧
    bls9R u - bls9Q u * u = 1 ∧
    IsCoprime (bls9R u) u := by
  have hord : bls9P u + 1 - bls9T u = 9 * u ^ 2 * bls9R u := by
    dsimp only [bls9P, bls9T, bls9X]
    ring
  have hbez : bls9R u - bls9Q u * u = 1 := by
    dsimp only [bls9R, bls9Q]
    ring
  have hcop : IsCoprime (bls9R u) u := by
    refine ⟨1, -(bls9Q u), ?_⟩
    linear_combination hbez
  exact ⟨hord, hbez, hcop⟩

/-- Full cofactor coprimality: `IsCoprime (bls9R u) (9 * u^2)` for every `u : ℤ`. -/
theorem bls9_isCoprime_r_cofactor (u : ℤ) :
    IsCoprime (bls9R u) (9 * u ^ 2) := by
  have h3 : IsCoprime (bls9R u) 3 := by
    refine ⟨1, -(81 * u ^ 6 + 162 * u ^ 5 + 135 * u ^ 4 + 63 * u ^ 3 + 18 * u ^ 2 + 3 * u), ?_⟩
    dsimp only [bls9R]
    ring
  have hu : IsCoprime (bls9R u) u := (H2 u).2.2
  have h9 : IsCoprime (bls9R u) (3 ^ 2) := h3.pow_right
  have hu2 : IsCoprime (bls9R u) (u ^ 2) := hu.pow_right
  simpa [show (3 : ℤ) ^ 2 = 9 by norm_num] using h9.mul_right hu2

/-- Cofactor clearing in any `AddCommGroup G`: any point `P` killed by
`#E = 9 * u^2 * r_9(u)` maps under `[9 * u^2]` into `G_1 = E[r_9(u)]`. -/
theorem bls9_cofactor_clearing {G : Type*} [AddCommGroup G] (u : ℤ) (P : G)
    (hE : (9 * u ^ 2 * bls9R u) • P = 0) :
    bls9R u • ((9 * u ^ 2) • P) = 0 := by
  rw [← mul_zsmul, mul_comm (bls9R u) (9 * u ^ 2)]
  exact hE

/-- Trivial intersection `G_1 ∩ E[9*u^2] = {0}` in any `AddCommGroup G`:
no nonzero `r_9(u)`-torsion point can be annihilated by the cofactor `9*u^2`. -/
theorem bls9_subgroup_cofactor_disjoint {G : Type*} [AddCommGroup G] (u : ℤ) (P : G)
    (hr : bls9R u • P = 0)
    (hh : (9 * u ^ 2) • P = 0) :
    P = 0 := by
  rcases bls9_isCoprime_r_cofactor u with ⟨a, b, hab⟩
  calc
    P = (1 : ℤ) • P := (one_zsmul P).symm
    _ = (a * bls9R u + b * (9 * u ^ 2)) • P := by rw [hab]
    _ = (a * bls9R u) • P + (b * (9 * u ^ 2)) • P := by rw [add_zsmul]
    _ = a • (bls9R u • P) + b • ((9 * u ^ 2) • P) := by rw [mul_zsmul, mul_zsmul]
    _ = a • (0 : G) + b • (0 : G) := by rw [hr, hh]
    _ = 0 := by simp

end ECDLP.R399J0
