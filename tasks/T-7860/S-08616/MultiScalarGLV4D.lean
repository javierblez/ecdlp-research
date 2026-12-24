import Mathlib

/-!
# T-7860 companion: 4D Straus evaluation and 4-base GLV reconstruction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
4D GLV-Straus multi-scalar verification:
`[u1]G + [u2]Q = [u1a]G + [u1b]phi(G) + [u2a]Q + [u2b]phi(Q)`.
-/

namespace MultiScalarGLV4D

/-- MSB-first signed-digit 4-tuple evaluation. -/
def eval4Aux (acc : ℤ × ℤ × ℤ × ℤ) :
    List (ℤ × ℤ × ℤ × ℤ) → ℤ × ℤ × ℤ × ℤ
  | [] => acc
  | (b₁, b₂, b₃, b₄) :: rest =>
    eval4Aux (2 * acc.1 + b₁, 2 * acc.2.1 + b₂,
      2 * acc.2.2.1 + b₃, 2 * acc.2.2.2 + b₄) rest

/-- Evaluated 4-tuple value of a signed-digit list (starting at zero). -/
def eval4 (digits : List (ℤ × ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  eval4Aux (0, 0, 0, 0) digits

/-- 4D binary Straus simultaneous scalar multiplication accumulator in any
`AddCommGroup G`, with four bases `B₁, B₂, B₃, B₄`. -/
def straus4Aux {G : Type*} [AddCommGroup G] (B₁ B₂ B₃ B₄ : G) (acc : G) :
    List (ℤ × ℤ × ℤ × ℤ) → G
  | [] => acc
  | (b₁, b₂, b₃, b₄) :: rest =>
    straus4Aux B₁ B₂ B₃ B₄
      ((2 : ℤ) • acc + (b₁ • B₁ + b₂ • B₂ + b₃ • B₃ + b₄ • B₄)) rest

/-- 4D Straus evaluation from the identity accumulator. -/
def straus4Eval {G : Type*} [AddCommGroup G] (B₁ B₂ B₃ B₄ : G)
    (digits : List (ℤ × ℤ × ℤ × ℤ)) : G :=
  straus4Aux B₁ B₂ B₃ B₄ 0 digits

/-- Inductive correctness of 4D Straus evaluation. -/
theorem straus4_aux_correct {G : Type*} [AddCommGroup G] (B₁ B₂ B₃ B₄ : G) :
    ∀ (digits : List (ℤ × ℤ × ℤ × ℤ)) (a₁ a₂ a₃ a₄ : ℤ),
      straus4Aux B₁ B₂ B₃ B₄
          (a₁ • B₁ + a₂ • B₂ + a₃ • B₃ + a₄ • B₄) digits =
        (eval4Aux (a₁, a₂, a₃, a₄) digits).1 • B₁ +
          (eval4Aux (a₁, a₂, a₃, a₄) digits).2.1 • B₂ +
          (eval4Aux (a₁, a₂, a₃, a₄) digits).2.2.1 • B₃ +
          (eval4Aux (a₁, a₂, a₃, a₄) digits).2.2.2 • B₄
  | [], a₁, a₂, a₃, a₄ => rfl
  | (b₁, b₂, b₃, b₄) :: rest, a₁, a₂, a₃, a₄ => by
    have hstep :
        (2 : ℤ) • (a₁ • B₁ + a₂ • B₂ + a₃ • B₃ + a₄ • B₄) +
            (b₁ • B₁ + b₂ • B₂ + b₃ • B₃ + b₄ • B₄) =
          (2 * a₁ + b₁) • B₁ + (2 * a₂ + b₂) • B₂ +
            (2 * a₃ + b₃) • B₃ + (2 * a₄ + b₄) • B₄ := by
      simp only [smul_add, ← mul_zsmul, add_zsmul]
      abel
    simp only [straus4Aux, eval4Aux]
    rw [hstep]
    exact straus4_aux_correct B₁ B₂ B₃ B₄ rest
      (2 * a₁ + b₁) (2 * a₂ + b₂) (2 * a₃ + b₃) (2 * a₄ + b₄)

/-- Exact 4D Straus list correctness for arbitrary signed-digit lists. -/
theorem straus4_list_correct {G : Type*} [AddCommGroup G] (B₁ B₂ B₃ B₄ : G)
    (digits : List (ℤ × ℤ × ℤ × ℤ)) :
    straus4Eval B₁ B₂ B₃ B₄ digits =
      (eval4 digits).1 • B₁ + (eval4 digits).2.1 • B₂ +
        (eval4 digits).2.2.1 • B₃ + (eval4 digits).2.2.2 • B₄ := by
  unfold straus4Eval eval4
  have h0 : (0 : G) = (0 : ℤ) • B₁ + (0 : ℤ) • B₂ +
      (0 : ℤ) • B₃ + (0 : ℤ) • B₄ := by simp
  rw [h0]
  exact straus4_aux_correct B₁ B₂ B₃ B₄ digits 0 0 0 0

/-- **4-base GLV reconstruction**: if `phi P = lam • P`, `phi Q = lam • Q`,
`(r : ℤ) • P = 0`, `(r : ℤ) • Q = 0`, and the public scalars satisfy
`r ∣ u1 - (u1a + u1b * lam)` and `r ∣ u2 - (u2a + u2b * lam)`, then the 4D
GLV expression equals `u1 • P + u2 • Q`. -/
theorem glv4_reconstruct {G : Type*} [AddCommGroup G] {r : ℕ} {P Q : G}
    (hrP : (r : ℤ) • P = 0) (hrQ : (r : ℤ) • Q = 0)
    (phi : G →+ G) {lam u1a u1b u2a u2b u1 u2 : ℤ}
    (hphiP : phi P = lam • P) (hphiQ : phi Q = lam • Q)
    (h1 : (r : ℤ) ∣ u1 - (u1a + u1b * lam))
    (h2 : (r : ℤ) ∣ u2 - (u2a + u2b * lam)) :
    u1a • P + u1b • (phi P) + u2a • Q + u2b • (phi Q) =
      u1 • P + u2 • Q := by
  rw [hphiP, hphiQ]
  have hP : u1a • P + u1b • (lam • P) = (u1a + u1b * lam) • P := by
    rw [add_zsmul, mul_zsmul]
  have hQ : u2a • Q + u2b • (lam • Q) = (u2a + u2b * lam) • Q := by
    rw [add_zsmul, mul_zsmul]
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  have hu1 : u1 = (u1a + u1b * lam) + c1 * (r : ℤ) := by linarith
  have hu2 : u2 = (u2a + u2b * lam) + c2 * (r : ℤ) := by linarith
  calc
    u1a • P + u1b • (lam • P) + u2a • Q + u2b • (lam • Q)
        = (u1a • P + u1b • (lam • P)) + (u2a • Q + u2b • (lam • Q)) := by abel
    _ = (u1a + u1b * lam) • P + (u2a + u2b * lam) • Q := by rw [hP, hQ]
    _ = u1 • P + u2 • Q := by
      rw [hu1, hu2]
      simp only [add_zsmul, mul_zsmul, hrP, hrQ, smul_zero, add_zero]

/-- **4D two-scalar decomposition congruence**: two separate GLV
decompositions of `u1` and `u2` can be combined into one congruence for
`u1 + u2` without changing lattice residues. -/
theorem glv4_decomp_pair_mod {r u1a u1b u2a u2b lam u1 u2 : ℤ}
    (h1 : r ∣ u1 - (u1a + u1b * lam))
    (h2 : r ∣ u2 - (u2a + u2b * lam)) :
    r ∣ (u1 + u2) - ((u1a + u2a) + (u1b + u2b) * lam) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  exact ⟨c1 + c2, by linear_combination hc1 + hc2⟩

/-- **Signed-digit sign folding** for 4D Straus: if `u_i` is decomposed into
signed coefficients with signs folded into bases `B_i` and magnitudes `a_i`,
the two expressions agree (the `zsmul` sign identity). -/
theorem signed_fold_four {G : Type*} [AddCommGroup G]
    (B₁ B₂ B₃ B₄ : G) (k₁ k₂ k₃ k₄ : ℤ)
    (s₁ s₂ s₃ s₄ : ℤ) (a₁ a₂ a₃ a₄ : ℤ)
    (hk₁ : k₁ = s₁ * a₁) (hk₂ : k₂ = s₂ * a₂)
    (hk₃ : k₃ = s₃ * a₃) (hk₄ : k₄ = s₄ * a₄) :
    k₁ • B₁ + k₂ • B₂ + k₃ • B₃ + k₄ • B₄ =
      a₁ • (s₁ • B₁) + a₂ • (s₂ • B₂) +
        a₃ • (s₃ • B₃) + a₄ • (s₄ • B₄) := by
  subst hk₁; subst hk₂; subst hk₃; subst hk₄
  simp only [← mul_zsmul]
  ring_nf

end MultiScalarGLV4D
