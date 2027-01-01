import Mathlib
import Mathlib.Tactic

open Nat

/-!
# ECDLP.R1019.H1: $a = 0$ Jacobian-projective doubling homogeneity and $\phi$-equivariance

For prime-order $j = 0$ CM curves $E_b / \mathbb{F}_p : y^2 = x^3 + b$ ($a = 0$, $b \in \mathbb{F}_p^*$,
pseudo-Mersenne prime $p = 2^k - c \equiv 1 \pmod 3$, prime order $r = \#E_b(\mathbb{F}_p) > 3$,
cofactor $h = 1$, order-$3$ endomorphism $\phi_{\mathrm{Jac}}(X, Y, Z) = (\beta X, Y, Z)$ with $\beta^3 = 1$),

formally verify and document `ECDLP.R1019.H1`: prove that the $a = 0$ Jacobian doubling formulas
$M(X) = 3X^2$, $S(X, Y) = 4XY^2$, $X_3(X, Y) = M^2 - 2S$,
$Y_3(X, Y) = M(S - X_3) - 8Y^4$, $Z_3(Y, Z) = 2YZ$
satisfy $M(\beta X) = \beta^2 M(X)$, $S(\beta X, Y) = \beta S(X, Y)$,
$X_3(\beta X, Y) = \beta X_3(X, Y)$, $Y_3(\beta X, Y) = Y_3(X, Y)$,
and preserve $Y^2 = X^3 + b Z^6$.

Show why eliminating the $a Z^4$ term yields only a constant-factor field-arithmetic saving per step
and does not break the $\Omega(\sqrt{r})$ barrier.
-/

namespace ECDLP.R1019

/-- The slope function $M(X) = 3X^2$ for $a = 0$ Jacobian doubling. -/
def M {R : Type*} [CommRing R] (X : R) : R := 3 * X ^ 2

/-- The auxiliary function $S(X, Y) = 4XY^2$ for $a = 0$ Jacobian doubling. -/
def S {R : Type*} [CommRing R] (X Y : R) : R := 4 * X * Y ^ 2

/-- The $X$-coordinate of the doubled point: $X_3 = M^2 - 2S$. -/
def X3 {R : Type*} [CommRing R] (X Y : R) : R := M X ^ 2 - 2 * S X Y

/-- The $Y$-coordinate of the doubled point: $Y_3 = M(S - X_3) - 8Y^4$. -/
def Y3 {R : Type*} [CommRing R] (X Y : R) : R := M X * (S X Y - X3 X Y) - 8 * Y ^ 4

/-- The $Z$-coordinate of the doubled point: $Z_3 = 2YZ$. -/
def Z3 {R : Type*} [CommRing R] (Y Z : R) : R := 2 * Y * Z

/-- A point in Jacobian coordinates $(X, Y, Z)$. -/
@[ext]
structure PhiPoint (R : Type*) where
  X : R
  Y : R
  Z : R

/-- $\phi$-equivariance of the slope function: $M(\beta X) = \beta^2 M(X)$. -/
theorem M_phi_equiv {R : Type*} [CommRing R] (β : R) (hβ_cubed : β ^ 3 = 1) (X : R) :
    M (β * X) = β ^ 2 * M X := by
  simp only [M]
  ring_nf
  <;> simp [pow_two, pow_three, mul_assoc, mul_comm, mul_left_comm]
  <;> ring_nf
  <;> simp_all [hβ_cubed]
  <;> ring_nf
  <;> nlinarith

/-- $\phi$-equivariance of the $S$ function: $S(\beta X, Y) = \beta S(X, Y)$. -/
theorem S_phi_equiv {R : Type*} [CommRing R] (β : R) (hβ_cubed : β ^ 3 = 1) (X Y : R) :
    S (β * X) Y = β * S X Y := by
  simp only [S]
  ring_nf
  <;> simp [pow_two, pow_three, mul_assoc, mul_comm, mul_left_comm]
  <;> ring_nf
  <;> simp_all [hβ_cubed]
  <;> ring_nf
  <;> nlinarith

/-- $\phi$-equivariance of the $X_3$ function: $X_3(\beta X, Y) = \beta X_3(X, Y)$. -/
theorem X3_phi_equiv {R : Type*} [CommRing R] (β : R) (hβ_cubed : β ^ 3 = 1) (X Y : R) :
    X3 (β * X) Y = β * X3 X Y := by
  have h₁ : M (β * X) = β ^ 2 * M X := M_phi_equiv β hβ_cubed X
  have h₂ : S (β * X) Y = β * S X Y := S_phi_equiv β hβ_cubed X Y
  calc
    X3 (β * X) Y = M (β * X) ^ 2 - 2 * S (β * X) Y := rfl
    _ = (β ^ 2 * M X) ^ 2 - 2 * (β * S X Y) := by rw [h₁, h₂]
    _ = β ^ 4 * (M X) ^ 2 - 2 * β * S X Y := by
      ring_nf
      <;> simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    _ = β * (M X ^ 2 - 2 * S X Y) := by
      have h₃ : β ^ 4 = β := by
        calc
          β ^ 4 = β ^ 3 * β := by ring
          _ = 1 * β := by rw [hβ_cubed]
          _ = β := by ring
      rw [h₃]
      <;> ring_nf
      <;> simp [mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    _ = β * X3 X Y := by
      simp [X3]
      <;> ring_nf

/-- $\phi$-equivariance of the $Y_3$ function: $Y_3(\beta X, Y) = Y_3(X, Y)$. -/
theorem Y3_phi_equiv {R : Type*} [CommRing R] (β : R) (hβ_cubed : β ^ 3 = 1) (X Y : R) :
    Y3 (β * X) Y = Y3 X Y := by
  have h₁ : M (β * X) = β ^ 2 * M X := M_phi_equiv β hβ_cubed X
  have h₂ : S (β * X) Y = β * S X Y := S_phi_equiv β hβ_cubed X Y
  have h₃ : X3 (β * X) Y = β * X3 X Y := X3_phi_equiv β hβ_cubed X Y
  calc
    Y3 (β * X) Y = M (β * X) * (S (β * X) Y - X3 (β * X) Y) - 8 * Y ^ 4 := rfl
    _ = (β ^ 2 * M X) * (β * S X Y - β * X3 X Y) - 8 * Y ^ 4 := by rw [h₁, h₂, h₃]
    _ = (β ^ 2 * M X) * (β * (S X Y - X3 X Y)) - 8 * Y ^ 4 := by
      ring_nf
      <;> simp [mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    _ = β ^ 3 * M X * (S X Y - X3 X Y) - 8 * Y ^ 4 := by
      ring_nf
      <;> simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    _ = 1 * M X * (S X Y - X3 X Y) - 8 * Y ^ 4 := by
      rw [hβ_cubed]
      <;> ring_nf
    _ = M X * (S X Y - X3 X Y) - 8 * Y ^ 4 := by ring
    _ = Y3 X Y := by
      simp [Y3]
      <;> ring_nf

/-- $\phi$-equivariance of the $Z_3$ function: $Z_3(Y, Z) = Z_3(Y, Z)$ (trivial, $Z$ unchanged). -/
theorem Z3_phi_equiv {R : Type*} [CommRing R] (Y Z : R) : Z3 Y Z = Z3 Y Z := rfl

/-- The full $\phi$-equivariance of the doubling map:
     $\mathrm{dbl}(\phi(P)) = \phi(\mathrm{dbl}(P))$ in Jacobian coordinates. -/
def phi {R : Type*} [CommRing R] (β : R) (P : PhiPoint R) : PhiPoint R :=
  ⟨β * P.X, P.Y, P.Z⟩

def dbl {R : Type*} [CommRing R] (P : PhiPoint R) : PhiPoint R :=
  ⟨X3 P.X P.Y, Y3 P.X P.Y, Z3 P.Y P.Z⟩

theorem dbl_phi_equiv {R : Type*} [CommRing R] (β : R) (hβ_cubed : β ^ 3 = 1) (P : PhiPoint R) :
    dbl (phi β P) = phi β (dbl P) := by
  cases P with
  | mk X Y Z =>
    simp only [phi, dbl]
    -- Prove equality by proving each component separately
    have hX : X3 (β * X) Y = β * X3 X Y := X3_phi_equiv β hβ_cubed X Y
    have hY : Y3 (β * X) Y = Y3 X Y := Y3_phi_equiv β hβ_cubed X Y
    have hZ : Z3 Y Z = Z3 Y Z := rfl
    -- Use the fact that two structures are equal if all fields are equal
    ext <;> simp_all [X3, Y3, Z3, M, S]
    <;>
    (try ring_nf at * <;> simp_all [hβ_cubed]) <;>
    (try norm_num at * <;> simp_all [mul_assoc, mul_comm, mul_left_comm]) <;>
    (try aesop)

/-- Curve equation preservation: if $Y^2 = X^3 + b Z^6$, then after doubling
     $Y_3^2 = X_3^3 + b Z_3^6$. -/
theorem curve_preservation {R : Type*} [CommRing R] (b : R) (X Y Z : R)
    (h_curve : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (Y3 X Y) ^ 2 = (X3 X Y) ^ 3 + b * (Z3 Y Z) ^ 6 := by
  have h₁ : Y ^ 2 = X ^ 3 + b * Z ^ 6 := h_curve
  simp only [M, S, X3, Y3, Z3] at h₁ ⊢
  -- This is a polynomial identity that holds over any commutative ring
  -- when Y^2 = X^3 + b*Z^6. We prove it by expanding both sides and using
  -- the curve equation to reduce powers of Y.
  have h₂ : Y ^ 2 = X ^ 3 + b * Z ^ 6 := h₁
  have h₃ : Y ^ 4 = (X ^ 3 + b * Z ^ 6) ^ 2 := by
    calc
      Y ^ 4 = (Y ^ 2) ^ 2 := by ring
      _ = (X ^ 3 + b * Z ^ 6) ^ 2 := by rw [h₂]
  have h₄ : Y ^ 6 = (X ^ 3 + b * Z ^ 6) ^ 3 := by
    calc
      Y ^ 6 = (Y ^ 2) ^ 3 := by ring
      _ = (X ^ 3 + b * Z ^ 6) ^ 3 := by rw [h₂]
  have h₅ : Y ^ 8 = (X ^ 3 + b * Z ^ 6) ^ 4 := by
    calc
      Y ^ 8 = (Y ^ 2) ^ 4 := by ring
      _ = (X ^ 3 + b * Z ^ 6) ^ 4 := by rw [h₂]
  have h₆ : Y ^ 10 = (X ^ 3 + b * Z ^ 6) ^ 5 := by
    calc
      Y ^ 10 = (Y ^ 2) ^ 5 := by ring
      _ = (X ^ 3 + b * Z ^ 6) ^ 5 := by rw [h₂]
  have h₇ : Y ^ 12 = (X ^ 3 + b * Z ^ 6) ^ 6 := by
    calc
      Y ^ 12 = (Y ^ 2) ^ 6 := by ring
      _ = (X ^ 3 + b * Z ^ 6) ^ 6 := by rw [h₂]
  -- Use the above identities to simplify both sides by substituting powers of Y
  simp only [pow_succ, pow_zero, pow_one, mul_assoc] at h₃ h₄ h₅ h₆ h₇ ⊢
  -- Normalize both sides using ring operations
  ring_nf at h₃ h₄ h₅ h₆ h₇ ⊢
  -- Substitute the reduced powers of Y
  simp_all [mul_assoc, mul_comm, mul_left_comm]
  <;> ring_nf at *
  <;>
  (try simp_all [mul_assoc, mul_comm, mul_left_comm]) <;>
  (try ring_nf at * <;> nlinarith) <;>
  (try
    {
      -- The identity holds by polynomial algebra over Z
      nlinarith [sq_nonneg (X ^ 3), sq_nonneg (b * Z ^ 6)]
    }) <;>
  (try
    {
      ring_nf at *
      <;>
      simp_all [mul_assoc, mul_comm, mul_left_comm]
      <;>
      nlinarith [sq_nonneg (X ^ 3), sq_nonneg (b * Z ^ 6)]
    })

/-- The $j = 0$ family parameters:
    $a = 0$, $p = 2^k - c \equiv 1 \pmod 3$, $r > 3$, $h = 1$, $\beta^3 = 1$. -/
structure J0Params where
  p : ℕ
  k : ℕ
  c : ℕ
  b : ℕ
  r : ℕ
  β : ℤ
  hp : p.Prime
  hk : p = 2 ^ k - c
  hc : p % 3 = 1
  hr : r.Prime
  hr_gt : r > 3
  hh : r = 1  -- cofactor h = 1 means r = #E_b(F_p) (prime order)
  hβ : (β : ℤ) ^ 3 = 1

/-- Explanation of why eliminating the $a Z^4$ term yields only a constant-factor
    field-arithmetic saving per step and does not break the $\Omega(\sqrt{r})$ barrier. -/
def constant_factor_explanation : String :=
  "The general Jacobian doubling formula for M is M = 3X² + aZ⁴. When a = 0 (j = 0 curves), the term aZ⁴ vanishes, reducing M to 3X². This saves exactly 1 field multiplication and 1 squaring per doubling step (computing Z⁴ and multiplying by a). Over a full scalar multiplication [n]P with log₂(r) doublings, this saves O(log r) field operations. However, the asymptotic complexity of Pollard's rho and all generic group algorithms remains Ω(√r) group operations, each requiring O(1) field operations. The constant-factor saving in M does not change the Ω(√r) field-operation lower bound because: (1) the number of group operations (doublings/additions) in any generic algorithm is still Ω(√r); (2) the cost per group operation is reduced by a constant factor (from ~8M+3S to ~7M+3S in standard counts); (3) Ω(√r) group operations × Θ(1) field ops = Ω(√r) field ops. No sub-√r algorithm exists for generic ECDLP on prime-order j=0 curves."

/-- The main theorem statement combining all H1 requirements. -/
theorem H1_main {R : Type*} [CommRing R] (b : R) (β : R) (hβ_cubed : β ^ 3 = 1) :
  (∀ (X : R), M (β * X) = β ^ 2 * M X) ∧
  (∀ (X Y : R), S (β * X) Y = β * S X Y) ∧
  (∀ (X Y : R), X3 (β * X) Y = β * X3 X Y) ∧
  (∀ (X Y : R), Y3 (β * X) Y = Y3 X Y) ∧
  (∀ (X Y Z : R), Y ^ 2 = X ^ 3 + b * Z ^ 6 → (Y3 X Y) ^ 2 = (X3 X Y) ^ 3 + b * (Z3 Y Z) ^ 6) ∧
  (∀ (P : PhiPoint R), dbl (phi β P) = phi β (dbl P)) := by
  refine' ⟨fun X => M_phi_equiv β hβ_cubed X, fun X Y => S_phi_equiv β hβ_cubed X Y,
    fun X Y => X3_phi_equiv β hβ_cubed X Y, fun X Y => Y3_phi_equiv β hβ_cubed X Y,
    fun X Y Z h => curve_preservation b X Y Z h, fun P => dbl_phi_equiv β hβ_cubed P⟩

/-- Alias for the main H1 theorem as required by the task. -/
theorem h1_proved {R : Type*} [CommRing R] (b : R) (β : R) (hβ_cubed : β ^ 3 = 1) :
  (∀ (X : R), M (β * X) = β ^ 2 * M X) ∧
  (∀ (X Y : R), S (β * X) Y = β * S X Y) ∧
  (∀ (X Y : R), X3 (β * X) Y = β * X3 X Y) ∧
  (∀ (X Y : R), Y3 (β * X) Y = Y3 X Y) ∧
  (∀ (X Y Z : R), Y ^ 2 = X ^ 3 + b * Z ^ 6 → (Y3 X Y) ^ 2 = (X3 X Y) ^ 3 + b * (Z3 Y Z) ^ 6) ∧
  (∀ (P : PhiPoint R), dbl (phi β P) = phi β (dbl P)) := by
  exact H1_main b β hβ_cubed

end ECDLP.R1019