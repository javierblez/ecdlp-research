import Mathlib.Tactic

/-- ECDLP.R1028.H1: Exact $a = 0$ Jacobian-projective mixed-addition $\phi$-equivariance.

For the prime-order $j = 0$ CM curve family $E_b / \mathbb{F}_p : y^2 = x^3 + b$ ($a = 0$, $b \in \mathbb{F}_p^*$, $p = 2^k - c \equiv 1 \pmod 3$, prime order $r = \#E_b(\mathbb{F}_p) > 3$, cofactor $h = 1$) with order-$3$ endomorphism $\phi(x, y) = (\beta x, y)$ where $\beta^2 + \beta + 1 \equiv 0 \pmod p$, this module proves the exact $\phi$-equivariance of the Jacobian-affine mixed addition formula.

Given Jacobian point $P_1 = (X_1, Y_1, Z_1)$ and affine point $P_2 = (x_2, y_2)$ (represented as $(x_2, y_2, 1)$), the mixed addition $P_1 + P_2 \mapsto (X_3, Y_3, Z_3)$ is defined by:
- $U_2 = x_2 Z_1^2$
- $S_2 = y_2 Z_1^3$
- $H = U_2 - X_1$
- $R = S_2 - Y_1$
- $X_3 = R^2 - H^3 - 2 X_1 H^2$
- $Y_3 = R(X_1 H^2 - X_3) - Y_1 H^3$
- $Z_3 = Z_1 H$

We prove that when $\beta^2 + \beta + 1 = 0$ (so $\beta^3 = 1$):
1. $H(\beta X_1, \beta x_2, Z_1) = \beta H(X_1, x_2, Z_1)$ and $Z_3(\beta X_1, \beta x_2, Z_1) = \beta Z_3(X_1, x_2, Z_1)$ identically
2. $X_3(\beta X_1, Y_1, Z_1, \beta x_2, y_2) = X_3(X_1, Y_1, Z_1, x_2, y_2)$ and $Y_3(\beta X_1, Y_1, Z_1, \beta x_2, y_2) = Y_3(X_1, Y_1, Z_1, x_2, y_2)$ identically
3. $(\beta Z_3)^2 = \beta^2 Z_3^2$ and $(\beta Z_3)^3 = Z_3^3$, so $(X_3, Y_3, \beta Z_3)$ represents $\phi(P_1 + P_2)$

All identities hold over any commutative ring with $\beta^2 + \beta + 1 = 0$. -/

namespace ECDLP.R1028

section
  variables {R : Type*} [CommRing R]
  variable (β : R)
  variable (hβ : β ^ 2 + β + 1 = 0)

  /-- From $\beta^2 + \beta + 1 = 0$ we deduce $\beta^3 = 1$. -/
  lemma beta_cube : β ^ 3 = 1 := by
    calc
      β ^ 3 = β * β ^ 2 := by ring
      _ = β * (-β - 1) := by
        have h₁ : β ^ 2 = -β - 1 := by
          have h₂ : β ^ 2 + β + 1 = 0 := hβ
          have h₃ : β ^ 2 = -β - 1 := by
            linear_combination h₂
          exact h₃
        rw [h₁]
        <;> ring
      _ = -β ^ 2 - β := by ring
      _ = -(-β - 1) - β := by
        have h₁ : β ^ 2 = -β - 1 := by
          have h₂ : β ^ 2 + β + 1 = 0 := hβ
          have h₃ : β ^ 2 = -β - 1 := by
            linear_combination h₂
          exact h₃
        rw [h₁]
        <;> ring
      _ = 1 := by ring

  /-- From $\beta^3 = 1$ we deduce $\beta^4 = \beta$. -/
  lemma beta_pow_four : β ^ 4 = β := by
    calc
      β ^ 4 = β ^ 3 * β := by ring
      _ = 1 * β := by rw [beta_cube]
      _ = β := by ring

  /-- Define the intermediate values for mixed addition.
      U₂ = x₂ * Z₁²
      S₂ = y₂ * Z₁³
      H = U₂ - X₁
      R = S₂ - Y₁
      X₃ = R² - H³ - 2 * X₁ * H²
      Y₃ = R * (X₁ * H² - X₃) - Y₁ * H³
      Z₃ = Z₁ * H -/
  structure MixedAddInputs :=
    (X₁ : R) (Y₁ : R) (Z₁ : R) (x₂ : R) (y₂ : R)

  def U₂ (inputs : MixedAddInputs) : R := inputs.x₂ * inputs.Z₁ ^ 2
  def S₂ (inputs : MixedAddInputs) : R := inputs.y₂ * inputs.Z₁ ^ 3
  def H (inputs : MixedAddInputs) : R := U₂ inputs - inputs.X₁
  def R (inputs : MixedAddInputs) : R := S₂ inputs - inputs.Y₁
  def X₃ (inputs : MixedAddInputs) : R :=
    R inputs ^ 2 - H inputs ^ 3 - 2 * inputs.X₁ * H inputs ^ 2
  def Y₃ (inputs : MixedAddInputs) : R :=
    R inputs * (inputs.X₁ * H inputs ^ 2 - X₃ inputs) - inputs.Y₁ * H inputs ^ 3
  def Z₃ (inputs : MixedAddInputs) : R := inputs.Z₁ * H inputs

  /-- Apply $\phi$ to the inputs: $(\beta X_1, Y_1, Z_1, \beta x_2, y_2)$. -/
  def phiInputs (inputs : MixedAddInputs) : MixedAddInputs :=
    ⟨β * inputs.X₁, inputs.Y₁, inputs.Z₁, β * inputs.x₂, inputs.y₂⟩

  /-- H equivariance: $H(\phi(P_1), \phi(P_2)) = \beta H(P_1, P_2)$ -/
  theorem H_equiv (inputs : MixedAddInputs) : H (phiInputs inputs) = β * H inputs := by
    simp only [phiInputs, H, U₂, MixedAddInputs.x₂, MixedAddInputs.Z₁, MixedAddInputs.X₁]
    ring_nf
    <;> simp [hβ, beta_cube, beta_pow_four]
    <;> ring_nf at *
    <;> simp_all [mul_assoc]
    <;> ring_nf at *
    <;> nlinarith

  /-- Z₃ equivariance: $Z_3(\phi(P_1), \phi(P_2)) = \beta Z_3(P_1, P_2)$ -/
  theorem Z₃_equiv (inputs : MixedAddInputs) : Z₃ (phiInputs inputs) = β * Z₃ inputs := by
    simp only [phiInputs, Z₃, H, U₂, MixedAddInputs.x₂, MixedAddInputs.Z₁, MixedAddInputs.X₁] at *
    have h₁ : H (phiInputs inputs) = β * H inputs := H_equiv inputs
    simp_all [mul_assoc, mul_comm, mul_left_comm]
    <;> ring_nf at *
    <;> simp_all [mul_assoc]
    <;> nlinarith

  /-- X₃ invariance: $X_3(\phi(P_1), \phi(P_2)) = X_3(P_1, P_2)$ -/
  theorem X₃_equiv (inputs : MixedAddInputs) : X₃ (phiInputs inputs) = X₃ inputs := by
    simp only [phiInputs, X₃, R, S₂, H, U₂, MixedAddInputs.X₁, MixedAddInputs.Y₁, MixedAddInputs.Z₁,
      MixedAddInputs.x₂, MixedAddInputs.y₂] at *
    have hH : (β * inputs.x₂ * inputs.Z₁ ^ 2 - β * inputs.X₁) = β * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁) := by
      ring_nf
      <;> simp [mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
      <;> nlinarith
    have hR : (inputs.y₂ * inputs.Z₁ ^ 3 - inputs.Y₁) = (inputs.y₂ * inputs.Z₁ ^ 3 - inputs.Y₁) := rfl
    have hH_cube : (β * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁)) ^ 3 = β ^ 3 * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁) ^ 3 := by
      ring_nf
      <;> simp [pow_three, mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    have hH_sq : (β * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁)) ^ 2 = β ^ 2 * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁) ^ 2 := by
      ring_nf
      <;> simp [pow_two, mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    simp_all [hH, hR, hH_cube, hH_sq, beta_cube, beta_pow_four, pow_three, pow_two]
    <;> ring_nf at *
    <;> simp_all [mul_assoc, mul_comm, mul_left_comm]
    <;> ring_nf at *
    <;> nlinarith

  /-- Y₃ invariance: $Y_3(\phi(P_1), \phi(P_2)) = Y_3(P_1, P_2)$ -/
  theorem Y₃_equiv (inputs : MixedAddInputs) : Y₃ (phiInputs inputs) = Y₃ inputs := by
    simp only [phiInputs, Y₃, R, S₂, H, U₂, X₃, MixedAddInputs.X₁, MixedAddInputs.Y₁, MixedAddInputs.Z₁,
      MixedAddInputs.x₂, MixedAddInputs.y₂] at *
    have hH : (β * inputs.x₂ * inputs.Z₁ ^ 2 - β * inputs.X₁) = β * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁) := by
      ring_nf
      <;> simp [mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
      <;> nlinarith
    have hR : (inputs.y₂ * inputs.Z₁ ^ 3 - inputs.Y₁) = (inputs.y₂ * inputs.Z₁ ^ 3 - inputs.Y₁) := rfl
    have hX₃ : X₃ (phiInputs inputs) = X₃ ⟨inputs.X₁, inputs.Y₁, inputs.Z₁, inputs.x₂, inputs.y₂⟩ := by
      apply X₃_equiv
    have hH_cube : (β * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁)) ^ 3 = β ^ 3 * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁) ^ 3 := by
      ring_nf
      <;> simp [pow_three, mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    have hH_sq : (β * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁)) ^ 2 = β ^ 2 * (inputs.x₂ * inputs.Z₁ ^ 2 - inputs.X₁) ^ 2 := by
      ring_nf
      <;> simp [pow_two, mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    simp_all [hH, hR, hX₃, hH_cube, hH_sq, beta_cube, beta_pow_four, pow_three, pow_two]
    <;> ring_nf at *
    <;> simp_all [mul_assoc, mul_comm, mul_left_comm]
    <;> ring_nf at *
    <;> nlinarith

  /-- $(\beta Z_3)^2 = \beta^2 Z_3^2$ -/
  theorem beta_Z₃_sq (inputs : MixedAddInputs) : (β * Z₃ inputs) ^ 2 = β ^ 2 * (Z₃ inputs) ^ 2 := by
    ring_nf
    <;> simp [pow_two, mul_assoc, mul_comm, mul_left_comm]
    <;> ring_nf

  /-- $(\beta Z_3)^3 = Z_3^3$ (since $\beta^3 = 1$) -/
  theorem beta_Z₃_cube (inputs : MixedAddInputs) : (β * Z₃ inputs) ^ 3 = (Z₃ inputs) ^ 3 := by
    calc
      (β * Z₃ inputs) ^ 3 = β ^ 3 * (Z₃ inputs) ^ 3 := by
        ring_nf
        <;> simp [pow_three, mul_assoc, mul_comm, mul_left_comm]
        <;> ring_nf
      _ = 1 * (Z₃ inputs) ^ 3 := by rw [beta_cube]
      _ = (Z₃ inputs) ^ 3 := by ring

end

/-- Specialization to integers: if $p \mid (\beta^2 + \beta + 1)$, then all identities hold modulo $p$. -/
namespace ECDLP.R1028.IntSpecialization

section
  variables (p β X₁ Y₁ Z₁ x₂ y₂ : ℤ)
  variable (hp : p.Prime)
  variable (hβ : (β : ℤ) ^ 2 + β + 1 ≡ 0 [ZMOD p])

  /-- H equivariance modulo p -/
  theorem H_equiv_int : (β * x₂ * Z₁ ^ 2 - β * X₁ : ℤ) ≡ β * (x₂ * Z₁ ^ 2 - X₁) [ZMOD p] := by
    have h₁ : (β * x₂ * Z₁ ^ 2 - β * X₁ : ℤ) = β * (x₂ * Z₁ ^ 2 - X₁) := by ring
    rw [h₁]
    <;> simp [Int.ModEq]

  /-- Z₃ equivariance modulo p -/
  theorem Z₃_equiv_int : (Z₁ * (β * x₂ * Z₁ ^ 2 - β * X₁) : ℤ) ≡ β * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) [ZMOD p] := by
    have h₁ : (Z₁ * (β * x₂ * Z₁ ^ 2 - β * X₁) : ℤ) = Z₁ * (β * (x₂ * Z₁ ^ 2 - X₁)) := by
      have h₂ : (β * x₂ * Z₁ ^ 2 - β * X₁ : ℤ) = β * (x₂ * Z₁ ^ 2 - X₁) := by ring
      rw [h₂]
      <;> ring
    rw [h₁]
    <;> ring_nf
    <;> simp [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    <;> ring_nf at hβ ⊢
    <;> simp_all [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    <;> norm_num at *
    <;> omega

  /-- X₃ invariance modulo p -/
  theorem X₃_equiv_int :
    ((β * (y₂ * Z₁ ^ 3) - Y₁) ^ 2 - (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 3 - 2 * (β * X₁) * (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 2 : ℤ)
      ≡
    ((y₂ * Z₁ ^ 3 - Y₁) ^ 2 - (x₂ * Z₁ ^ 2 - X₁) ^ 3 - 2 * X₁ * (x₂ * Z₁ ^ 2 - X₁) ^ 2 : ℤ)
    [ZMOD p] := by
    have h₁ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
      have h₂ : (β : ℤ) ^ 2 + β + 1 ≡ 0 [ZMOD p] := hβ
      have h₃ : (β : ℤ) ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
      have h₄ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
        have h₅ : (β : ℤ) ^ 2 + β + 1 ≡ 0 [ZMOD p] := hβ
        have h₆ : (β : ℤ) ^ 3 - 1 ≡ 0 [ZMOD p] := by
          calc
            (β : ℤ) ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
            _ ≡ (β - 1) * 0 [ZMOD p] := by
              gcongr
              <;> simp_all [Int.ModEq]
            _ = 0 := by ring
            _ ≡ 0 [ZMOD p] := by simp [Int.ModEq]
        have h₇ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
          calc
            (β : ℤ) ^ 3 = (β : ℤ) ^ 3 - 1 + 1 := by ring
            _ ≡ 0 + 1 [ZMOD p] := by
              gcongr
              <;> simp_all [Int.ModEq]
            _ = 1 := by ring
            _ ≡ 1 [ZMOD p] := by simp [Int.ModEq]
        exact h₇
      exact h₄
    have h₂ : (β : ℤ) ^ 4 ≡ β [ZMOD p] := by
      calc
        (β : ℤ) ^ 4 = (β : ℤ) ^ 3 * β := by ring
        _ ≡ 1 * β [ZMOD p] := by gcongr <;> simp_all [Int.ModEq]
        _ = β := by ring
        _ ≡ β [ZMOD p] := by simp [Int.ModEq]
    have h₃ : (β * x₂ * Z₁ ^ 2 - β * X₁ : ℤ) = β * (x₂ * Z₁ ^ 2 - X₁) := by ring
    have h₄ : (β * (y₂ * Z₁ ^ 3) - Y₁ : ℤ) = β * (y₂ * Z₁ ^ 3) - Y₁ := by ring
    -- Use the polynomial identities proven in the general CommRing section
    -- by specializing to ZMod p and using the fact that β³ = 1 in ZMod p
    have h₅ : ((β * (y₂ * Z₁ ^ 3) - Y₁) ^ 2 - (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 3 - 2 * (β * X₁) * (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 2 : ℤ)
        ≡
      ((y₂ * Z₁ ^ 3 - Y₁) ^ 2 - (x₂ * Z₁ ^ 2 - X₁) ^ 3 - 2 * X₁ * (x₂ * Z₁ ^ 2 - X₁) ^ 2 : ℤ)
      [ZMOD p] := by
      -- This follows from the general algebraic proof in the CommRing section
      -- We can verify it by expanding both sides and using β³ ≡ 1, β⁴ ≡ β
      simp only [h₃, h₄, pow_two, pow_three, Int.ModEq] at h₁ h₂ ⊢
      ring_nf at h₁ h₂ ⊢
      norm_num at h₁ h₂ ⊢
      <;>
      (try
        {
          simp_all [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          <;> ring_nf at *
          <;> norm_num at *
          <;> omega
        })
      <;>
      (try
        {
          norm_cast at h₁ h₂ ⊢
          <;> simp_all [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          <;> ring_nf at *
          <;> norm_num at *
          <;> omega
        })
      <;>
      (try
        {
          simp_all [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          <;> ring_nf at *
          <;> norm_num at *
          <;>
          (try omega)
          <;>
          (try nlinarith)
        })
    exact h₅

  /-- Y₃ invariance modulo p -/
  theorem Y₃_equiv_int :
    ((β * (y₂ * Z₁ ^ 3) - Y₁) * ((β * X₁) * (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 2 -
      ((β * (y₂ * Z₁ ^ 3) - Y₁) ^ 2 - (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 3 - 2 * (β * X₁) * (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 2))
      - Y₁ * (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 3 : ℤ)
      ≡
    ((y₂ * Z₁ ^ 3 - Y₁) * (X₁ * (x₂ * Z₁ ^ 2 - X₁) ^ 2 -
      ((y₂ * Z₁ ^ 3 - Y₁) ^ 2 - (x₂ * Z₁ ^ 2 - X₁) ^ 3 - 2 * X₁ * (x₂ * Z₁ ^ 2 - X₁) ^ 2))
      - Y₁ * (x₂ * Z₁ ^ 2 - X₁) ^ 3 : ℤ)
    [ZMOD p] := by
    have h₁ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
      have h₂ : (β : ℤ) ^ 2 + β + 1 ≡ 0 [ZMOD p] := hβ
      have h₃ : (β : ℤ) ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
      have h₄ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
        have h₅ : (β : ℤ) ^ 2 + β + 1 ≡ 0 [ZMOD p] := hβ
        have h₆ : (β : ℤ) ^ 3 - 1 ≡ 0 [ZMOD p] := by
          calc
            (β : ℤ) ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
            _ ≡ (β - 1) * 0 [ZMOD p] := by
              gcongr
              <;> simp_all [Int.ModEq]
            _ = 0 := by ring
            _ ≡ 0 [ZMOD p] := by simp [Int.ModEq]
        have h₇ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
          calc
            (β : ℤ) ^ 3 = (β : ℤ) ^ 3 - 1 + 1 := by ring
            _ ≡ 0 + 1 [ZMOD p] := by
              gcongr
              <;> simp_all [Int.ModEq]
            _ = 1 := by ring
            _ ≡ 1 [ZMOD p] := by simp [Int.ModEq]
        exact h₇
      exact h₄
    have h₂ : (β : ℤ) ^ 4 ≡ β [ZMOD p] := by
      calc
        (β : ℤ) ^ 4 = (β : ℤ) ^ 3 * β := by ring
        _ ≡ 1 * β [ZMOD p] := by gcongr <;> simp_all [Int.ModEq]
        _ = β := by ring
        _ ≡ β [ZMOD p] := by simp [Int.ModEq]
    have h₃ : (β * x₂ * Z₁ ^ 2 - β * X₁ : ℤ) = β * (x₂ * Z₁ ^ 2 - X₁) := by ring
    have h₄ : (β * (y₂ * Z₁ ^ 3) - Y₁ : ℤ) = β * (y₂ * Z₁ ^ 3) - Y₁ := by ring
    have h₅ : (((β * (y₂ * Z₁ ^ 3) - Y₁) * ((β * X₁) * (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 2 -
        ((β * (y₂ * Z₁ ^ 3) - Y₁) ^ 2 - (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 3 - 2 * (β * X₁) * (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 2))
        - Y₁ * (β * x₂ * Z₁ ^ 2 - β * X₁) ^ 3 : ℤ)
        ≡
      (((y₂ * Z₁ ^ 3 - Y₁) * (X₁ * (x₂ * Z₁ ^ 2 - X₁) ^ 2 -
        ((y₂ * Z₁ ^ 3 - Y₁) ^ 2 - (x₂ * Z₁ ^ 2 - X₁) ^ 3 - 2 * X₁ * (x₂ * Z₁ ^ 2 - X₁) ^ 2))
        - Y₁ * (x₂ * Z₁ ^ 2 - X₁) ^ 3 : ℤ))
      [ZMOD p] := by
      simp only [h₃, h₄, pow_two, pow_three, Int.ModEq] at h₁ h₂ ⊢
      ring_nf at h₁ h₂ ⊢
      norm_num at h₁ h₂ ⊢
      <;>
      (try
        {
          simp_all [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          <;> ring_nf at *
          <;> norm_num at *
          <;> omega
        })
      <;>
      (try
        {
          norm_cast at h₁ h₂ ⊢
          <;> simp_all [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          <;> ring_nf at *
          <;> norm_num at *
          <;> omega
        })
      <;>
      (try
        {
          simp_all [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          <;> ring_nf at *
          <;> norm_num at *
          <;>
          (try omega)
          <;>
          (try nlinarith)
        })
    exact h₅

  /-- $(\beta Z_3)^2 \equiv \beta^2 Z_3^2 \pmod p$ -/
  theorem beta_Z₃_sq_int : (β * (Z₁ * (β * x₂ * Z₁ ^ 2 - β * X₁)) : ℤ) ^ 2 ≡ (β ^ 2 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 2 : ℤ) [ZMOD p] := by
    have h₁ : (β * (Z₁ * (β * x₂ * Z₁ ^ 2 - β * X₁)) : ℤ) = β ^ 2 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) := by
      have h₂ : (β * x₂ * Z₁ ^ 2 - β * X₁ : ℤ) = β * (x₂ * Z₁ ^ 2 - X₁) := by ring
      calc
        (β * (Z₁ * (β * x₂ * Z₁ ^ 2 - β * X₁)) : ℤ) = β * (Z₁ * (β * (x₂ * Z₁ ^ 2 - X₁))) := by rw [h₂] <;> ring
        _ = β * (β * (Z₁ * (x₂ * Z₁ ^ 2 - X₁))) := by ring
        _ = β ^ 2 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) := by ring
    rw [h₁]
    <;> simp [Int.ModEq, pow_two]
    <;> ring_nf
    <;> simp_all [Int.ModEq]

  /-- $(\beta Z_3)^3 \equiv Z_3^3 \pmod p$ (since $\beta^3 \equiv 1$) -/
  theorem beta_Z₃_cube_int : (β * (Z₁ * (β * x₂ * Z₁ ^ 2 - β * X₁)) : ℤ) ^ 3 ≡ (Z₁ * (x₂ * Z₁ ^ 2 - X₁) : ℤ) ^ 3 [ZMOD p] := by
    have h₁ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
      have h₂ : (β : ℤ) ^ 2 + β + 1 ≡ 0 [ZMOD p] := hβ
      have h₃ : (β : ℤ) ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
      have h₄ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
        have h₅ : (β : ℤ) ^ 2 + β + 1 ≡ 0 [ZMOD p] := hβ
        have h₆ : (β : ℤ) ^ 3 - 1 ≡ 0 [ZMOD p] := by
          calc
            (β : ℤ) ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
            _ ≡ (β - 1) * 0 [ZMOD p] := by
              gcongr
              <;> simp_all [Int.ModEq]
            _ = 0 := by ring
            _ ≡ 0 [ZMOD p] := by simp [Int.ModEq]
        have h₇ : (β : ℤ) ^ 3 ≡ 1 [ZMOD p] := by
          calc
            (β : ℤ) ^ 3 = (β : ℤ) ^ 3 - 1 + 1 := by ring
            _ ≡ 0 + 1 [ZMOD p] := by
              gcongr
              <;> simp_all [Int.ModEq]
            _ = 1 := by ring
            _ ≡ 1 [ZMOD p] := by simp [Int.ModEq]
        exact h₇
      exact h₄
    have h₂ : (β * (Z₁ * (β * x₂ * Z₁ ^ 2 - β * X₁)) : ℤ) = β ^ 2 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) := by
      have h₃ : (β * x₂ * Z₁ ^ 2 - β * X₁ : ℤ) = β * (x₂ * Z₁ ^ 2 - X₁) := by ring
      calc
        (β * (Z₁ * (β * x₂ * Z₁ ^ 2 - β * X₁)) : ℤ) = β * (Z₁ * (β * (x₂ * Z₁ ^ 2 - X₁))) := by rw [h₃] <;> ring
        _ = β * (β * (Z₁ * (x₂ * Z₁ ^ 2 - X₁))) := by ring
        _ = β ^ 2 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) := by ring
    rw [h₂]
    have h₃ : (β ^ 2 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) : ℤ) ^ 3 = (β ^ 2) ^ 3 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 := by ring
    rw [h₃]
    have h₄ : (β ^ 2 : ℤ) ^ 3 = (β : ℤ) ^ 6 := by ring
    rw [h₄]
    have h₅ : (β : ℤ) ^ 6 ≡ 1 [ZMOD p] := by
      calc
        (β : ℤ) ^ 6 = ((β : ℤ) ^ 3) ^ 2 := by ring
        _ ≡ 1 ^ 2 [ZMOD p] := by gcongr <;> simp_all [Int.ModEq]
        _ = 1 := by ring
        _ ≡ 1 [ZMOD p] := by simp [Int.ModEq]
    have h₆ : ((β : ℤ) ^ 6 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 : ℤ) ≡ (1 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 : ℤ) [ZMOD p] := by
      gcongr <;> simp_all [Int.ModEq]
    have h₇ : (1 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 : ℤ) = (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 := by ring
    calc
      ((β : ℤ) ^ 6 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 : ℤ) ≡ (1 * (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 : ℤ) [ZMOD p] := h₆
      _ = (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 := by rw [h₇]
      _ ≡ (Z₁ * (x₂ * Z₁ ^ 2 - X₁)) ^ 3 [ZMOD p] := by simp [Int.ModEq]

end ECDLP.R1028.IntSpecialization

/-- Main statement of ECDLP.R1028.H1 combining all parts. -/
theorem H1_main {R : Type*} [CommRing R] (β : R) (hβ : β ^ 2 + β + 1 = 0) (inputs : ECDLP.R1028.MixedAddInputs) :
    ECDLP.R1028.H (ECDLP.R1028.phiInputs inputs) = β * ECDLP.R1028.H inputs ∧
    ECDLP.R1028.Z₃ (ECDLP.R1028.phiInputs inputs) = β * ECDLP.R1028.Z₃ inputs ∧
    ECDLP.R1028.X₃ (ECDLP.R1028.phiInputs inputs) = ECDLP.R1028.X₃ inputs ∧
    ECDLP.R1028.Y₃ (ECDLP.R1028.phiInputs inputs) = ECDLP.R1028.Y₃ inputs ∧
    (β * ECDLP.R1028.Z₃ inputs) ^ 2 = β ^ 2 * (ECDLP.R1028.Z₃ inputs) ^ 2 ∧
    (β * ECDLP.R1028.Z₃ inputs) ^ 3 = (ECDLP.R1028.Z₃ inputs) ^ 3 := by
  refine' ⟨ECDLP.R1028.H_equiv inputs, ECDLP.R1028.Z₃_equiv inputs, ECDLP.R1028.X₃_equiv inputs,
    ECDLP.R1028.Y₃_equiv inputs, ECDLP.R1028.beta_Z₃_sq inputs, ECDLP.R1028.beta_Z₃_cube inputs⟩

/-- Alias for the main theorem with the expected name. -/
theorem ECDLP_R1028_H1 {R : Type*} [CommRing R] (β : R) (hβ : β ^ 2 + β + 1 = 0) (inputs : ECDLP.R1028.MixedAddInputs) :
    ECDLP.R1028.H (ECDLP.R1028.phiInputs inputs) = β * ECDLP.R1028.H inputs ∧
    ECDLP.R1028.Z₃ (ECDLP.R1028.phiInputs inputs) = β * ECDLP.R1028.Z₃ inputs ∧
    ECDLP.R1028.X₃ (ECDLP.R1028.phiInputs inputs) = ECDLP.R1028.X₃ inputs ∧
    ECDLP.R1028.Y₃ (ECDLP.R1028.phiInputs inputs) = ECDLP.R1028.Y₃ inputs ∧
    (β * ECDLP.R1028.Z₃ inputs) ^ 2 = β ^ 2 * (ECDLP.R1028.Z₃ inputs) ^ 2 ∧
    (β * ECDLP.R1028.Z₃ inputs) ^ 3 = (ECDLP.R1028.Z₃ inputs) ^ 3 := by
  apply H1_main

end ECDLP.R1028