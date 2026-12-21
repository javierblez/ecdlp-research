import Mathlib

/-- If `phi P = lam • P` and `r • P = 0`, a scalar congruent to `k1 + k2 * lam`
modulo `r` acts on `P` as the GLV combination `k1 • P + k2 • phi P`. -/
theorem glv_scalar_reconstruction {G : Type*} [AddCommGroup G]
    (P : G) (phi : G →+ G) (lam r k k1 k2 : ℤ)
    (hphi : phi P = lam • P) (hr : r • P = 0)
    (hdvd : r ∣ k1 + k2 * lam - k) :
    k1 • P + k2 • phi P = k • P := by
  obtain ⟨m, hm⟩ := hdvd
  have hcomb : k1 • P + k2 • phi P = (k1 + k2 * lam) • P := by
    rw [hphi, ← mul_smul, ← add_smul]
  have hdiff : (k1 + k2 * lam - k) • P = 0 := by
    rw [hm, mul_comm r m, mul_smul, hr, smul_zero]
  have hsplit : (k1 + k2 * lam) • P = k • P := by
    have hzero : (k1 + k2 * lam) • P - k • P = 0 := by
      rw [← sub_smul]
      exact hdiff
    exact sub_eq_zero.mp hzero
  rw [hcomb, hsplit]

/-- If `phi ^ 2 + phi + 1 = 0` and `c • P + d • phi P = P`, then the
norm scalar `c ^ 2 - c * d + d ^ 2 + 1 - (2 * c - d)` annihilates `P`. -/
theorem glv_frobenius_annihilation {G : Type*} [AddCommGroup G]
    (phi : G →+ G) (hphi : ∀ Q : G, phi (phi Q) + phi Q + Q = 0)
    (P : G) (c d : ℤ)
    (hfix : c • P + d • phi P = P) :
    (c ^ 2 - c * d + d ^ 2 + 1 - (2 * c - d)) • P = 0 := by
  let alpha : G → G := fun Q => (c - 1) • Q + d • phi Q
  let conjA : G → G := fun Q => (c - 1 - d) • Q + (-d) • phi Q
  have halpha : alpha P = 0 := by
    change (c - 1) • P + d • phi P = 0
    have hsplit : (c - 1) • P + d • phi P = (c • P + d • phi P) - P := by
      rw [sub_smul, one_smul]
      abel
    rw [hsplit, hfix, sub_self]
  have hnorm : ∀ Q : G,
      conjA (alpha Q) = (c ^ 2 - c * d + d ^ 2 + 1 - (2 * c - d)) • Q := by
    intro Q
    have hphi2 : phi (phi Q) = -phi Q - Q := by
      have h := hphi Q
      have hassoc : (phi (phi Q) + phi Q) + Q = 0 := by
        simpa [add_assoc] using h
      have h' : phi (phi Q) + phi Q = -Q := eq_neg_of_add_eq_zero_left hassoc
      have h'' : phi (phi Q) = -Q - phi Q := eq_sub_of_add_eq h'
      rw [h'']
      abel
    have hphiA : phi (alpha Q) = (c - 1) • phi Q + d • phi (phi Q) := by
      change phi ((c - 1) • Q + d • phi Q) = (c - 1) • phi Q + d • phi (phi Q)
      rw [phi.map_add, map_zsmul, map_zsmul]
    change (c - 1 - d) • alpha Q + (-d) • phi (alpha Q) =
      (c ^ 2 - c * d + d ^ 2 + 1 - (2 * c - d)) • Q
    rw [hphiA, hphi2]
    change (c - 1 - d) • ((c - 1) • Q + d • phi Q) +
        (-d) • ((c - 1) • phi Q + d • (-phi Q - Q)) =
      (c ^ 2 - c * d + d ^ 2 + 1 - (2 * c - d)) • Q
    simp only [smul_add, smul_neg, smul_sub, ← mul_smul]
    module
  have hN : (c ^ 2 - c * d + d ^ 2 + 1 - (2 * c - d)) • P = conjA (alpha P) :=
    (hnorm P).symm
  rw [hN, halpha]
  change (c - 1 - d) • (0 : G) + (-d) • phi 0 = 0
  rw [phi.map_zero, smul_zero, smul_zero, add_zero]
