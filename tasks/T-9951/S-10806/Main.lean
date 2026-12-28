import Mathlib.Tactic

namespace ECDLP.R992

/-- Order-3 CM endomorphism on j = 0 curves E_b : y^2 = x^3 + b.

Let beta^2 + beta + 1 = 0 be the CM cube root of unity and let phi be the order-3
endomorphism phi(x, y) = (beta * x, y), so phi^2 + phi + 1 = 0 in End(E).
Define the degree-3 endomorphism tau = phi - phi^2 = sqrt(-3).

This module proves:
1. The Eisenstein delta identity: if beta^2 + beta + 1 = 0 then
   (beta - beta^2)^2 = -3.
2. The Eisenstein eigenvalue identity: if lambda^2 + lambda + 1 = 0 then
   (2 * lambda + 1)^2 = -3.
3. tau = phi - phi^2 commutes with the full order-6 automorphism group
   G_6 = <-1, phi>: tau commutes with negation (-1) and with phi. -/

-- Eisenstein delta identity: delta = beta - beta^2 satisfies delta^2 = -3.
theorem eisensteinDelta_sq {R : Type*} [CommRing R] (beta : R)
    (hb : beta ^ 2 + beta + 1 = 0) :
    (beta - beta ^ 2) ^ 2 = -3 := by
  have h₁ : beta ^ 2 + beta = -1 := by
    apply eq_of_sub_eq_zero
    calc
      (beta ^ 2 + beta : R) - (-1 : R) = beta ^ 2 + beta + 1 := by ring
      _ = 0 := hb
  have h₂ : beta ^ 3 = 1 := by
    calc
      beta ^ 3 = beta * beta ^ 2 := by ring
      _ = beta * (-beta - 1) := by
        have h₃ : beta ^ 2 = -beta - 1 := by
          apply eq_of_sub_eq_zero
          calc
            (beta ^ 2 : R) - (-beta - 1) = beta ^ 2 + beta + 1 := by ring
            _ = 0 := hb
        rw [h₃]
      _ = -beta ^ 2 - beta := by ring
      _ = -(beta ^ 2 + beta) := by ring
      _ = -(-1 : R) := by rw [h₁]
      _ = 1 := by ring
  calc
    (beta - beta ^ 2) ^ 2 = beta ^ 2 - 2 * beta ^ 3 + beta ^ 4 := by ring
    _ = beta ^ 2 - 2 * 1 + beta ^ 4 := by rw [h₂]
    _ = beta ^ 2 - 2 + beta * beta ^ 3 := by ring
    _ = beta ^ 2 - 2 + beta * 1 := by rw [h₂]
    _ = beta ^ 2 + beta - 2 := by ring
    _ = -1 - 2 := by rw [h₁]
    _ = -3 := by norm_num

-- Eisenstein eigenvalue identity: lambda^2 + lambda + 1 = 0 implies
-- (2 * lambda + 1)^2 = -3.
theorem eisensteinEigenvalue {R : Type*} [CommRing R] (lambda : R)
    (hl : lambda ^ 2 + lambda + 1 = 0) :
    (2 * lambda + 1 : R) ^ 2 = -3 := by
  have h₁ : lambda ^ 2 + lambda = -1 := by
    apply eq_of_sub_eq_zero
    calc
      (lambda ^ 2 + lambda : R) - (-1 : R) = lambda ^ 2 + lambda + 1 := by ring
      _ = 0 := hl
  calc
    (2 * lambda + 1 : R) ^ 2 = 4 * lambda ^ 2 + 4 * lambda + 1 := by ring
    _ = 4 * (lambda ^ 2 + lambda) + 1 := by ring
    _ = 4 * (-1 : R) + 1 := by rw [h₁]
    _ = -3 := by norm_num

-- tau = phi - phi^2 as a map on an additive abelian group G (points of E).
def tau {G : Type*} [AddCommGroup G] (phi : G → G)
    (hphi : ∀ x y : G, phi (x + y) = phi x + phi y) : G → G :=
  fun x => phi x - phi (phi x)

-- Additive endomorphisms send zero to zero: phi(0) = 0.
theorem phi_zero {G : Type*} [AddCommGroup G] {phi : G → G}
    (hphi : ∀ x y : G, phi (x + y) = phi x + phi y) :
    phi 0 = 0 := by
  have h₁ : phi 0 + phi 0 = phi 0 := by
    calc
      phi 0 + phi 0 = phi (0 + 0) := by apply Eq.symm; exact (hphi 0 0)
      _ = phi 0 := by simp [add_zero]
  -- phi 0 + phi 0 = phi 0 implies phi 0 = 0 in an abelian group.
  have h₂ : phi 0 + -phi 0 = 0 := by
    calc
      phi 0 + -phi 0 = phi 0 - phi 0 := by rw [← sub_eq_add_neg]
      _ = 0 := by simp [sub_self]
  have h₃ : phi 0 = phi 0 + (phi 0 + -phi 0) := by
    apply Eq.symm
    calc
      phi 0 + (phi 0 + -phi 0) = phi 0 + 0 := by rw [h₂]
      _ = phi 0 := by simp [add_zero]
  calc
    phi 0 = phi 0 + (phi 0 + -phi 0) := h₃
    _ = (phi 0 + phi 0) + -phi 0 := by rw [add_assoc]
    _ = phi 0 + -phi 0 := by rw [h₁]
    _ = 0 := h₂

-- Additive endomorphisms send negatives to negatives: phi(-x) = -phi(x).
theorem phi_neg {G : Type*} [AddCommGroup G] {phi : G → G}
    (hphi : ∀ x y : G, phi (x + y) = phi x + phi y) (x : G) :
    phi (-x) = - phi x := by
  have h₁ : phi 0 = 0 := phi_zero hphi
  have h₂ : phi x + phi (-x) = 0 := by
    calc
      phi x + phi (-x) = phi (x + -x) := by apply Eq.symm; exact (hphi x (-x))
      _ = phi 0 := by
        have h₃ : (x + -x : G) = 0 := by
          calc
            x + -x = x - x := by rw [← sub_eq_add_neg]
            _ = 0 := by simp [sub_self]
        rw [h₃]
      _ = 0 := by rw [h₁]
  -- phi x + phi (-x) = 0 implies phi (-x) = - phi x
  have h₃ : phi (-x) = - phi x := by
    apply eq_of_sub_eq_zero
    calc
      phi (-x) - (- phi x) = phi (-x) + phi x := by
        calc
          phi (-x) - (- phi x) = phi (-x) + - (- phi x) := by rw [sub_eq_add_neg]
          _ = phi (-x) + phi x := by rw [neg_neg]
      _ = phi x + phi (-x) := by rw [add_comm]
      _ = 0 := h₂
  exact h₃

-- Additive endomorphisms preserve subtraction: phi(a - b) = phi(a) - phi(b).
theorem phi_sub {G : Type*} [AddCommGroup G] {phi : G → G}
    (hphi : ∀ x y : G, phi (x + y) = phi x + phi y) (a b : G) :
    phi (a - b) = phi a - phi b := by
  have h₁ : phi (-b) = - phi b := phi_neg hphi b
  calc
    phi (a - b) = phi (a + -b) := by rw [sub_eq_add_neg]
    _ = phi a + phi (-b) := hphi a (-b)
    _ = phi a + - phi b := by rw [h₁]
    _ = phi a - phi b := by
      apply Eq.symm
      rw [sub_eq_add_neg]
      <;> rfl

-- tau commutes with negation (-1): tau(-x) = -tau(x).
theorem tau_commutes_neg {G : Type*} [AddCommGroup G] {phi : G → G}
    (hphi : ∀ x y : G, phi (x + y) = phi x + phi y) :
    ∀ (x : G), tau phi hphi (-x) = - (tau phi hphi x) := by
  intro x
  calc
    tau phi hphi (-x) = phi (-x) - phi (phi (-x)) := rfl
    _ = - (phi x) - phi (phi (-x)) := by rw [phi_neg hphi x]
    _ = - (phi x) - phi (- (phi x)) := by rw [phi_neg hphi x]
    _ = - (phi x) - (- (phi (phi x))) := by rw [phi_neg hphi (phi x)]
    _ = - (phi x) + phi (phi x) := by
      calc
        - (phi x) - (- (phi (phi x))) = - (phi x) + - (- (phi (phi x))) := by rw [sub_eq_add_neg]
        _ = - (phi x) + phi (phi x) := by rw [neg_neg]
    _ = - (phi x - phi (phi x)) := by
      have h₆ : - (phi x - phi (phi x)) = - (phi x) + phi (phi x) := by
        calc
          - (phi x - phi (phi x)) = - (phi x + - (phi (phi x))) := by rw [sub_eq_add_neg]
          _ = - (phi x) + - (- (phi (phi x))) := by rw [neg_add]
          _ = - (phi x) + phi (phi x) := by rw [neg_neg]
      apply Eq.symm
      exact h₆
    _ = - (tau phi hphi x) := rfl

-- tau commutes with phi: tau(phi x) = phi(tau x).
theorem tau_commutes_phi {G : Type*} [AddCommGroup G] {phi : G → G}
    (hphi : ∀ x y : G, phi (x + y) = phi x + phi y) :
    ∀ (x : G), tau phi hphi (phi x) = phi (tau phi hphi x) := by
  intro x
  calc
    tau phi hphi (phi x) = phi (phi x) - phi (phi (phi x)) := rfl
    _ = phi (phi x - phi (phi x)) := by
      rw [← phi_sub hphi (phi x) (phi (phi x))]
    _ = phi (tau phi hphi x) := rfl

-- Full G_6 commutation: tau commutes with both generators of G_6 = <-1, phi>.
theorem h2_proof {G : Type*} [AddCommGroup G] {phi : G → G}
    (hphi : ∀ x y : G, phi (x + y) = phi x + phi y) :
    (∀ x : G, tau phi hphi (-x) = - (tau phi hphi x)) ∧
    (∀ x : G, tau phi hphi (phi x) = phi (tau phi hphi x)) := by
  exact ⟨tau_commutes_neg hphi, tau_commutes_phi hphi⟩
