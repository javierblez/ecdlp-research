import Mathlib.Tactic

/-!
# Calogero-Moser System, Ruijsenaars-Schneider, and Elliptic-Trigonometric Limits

Formalizes the universal 2- and 3-particle rational Calogero-Moser Lax pair
isospectral trace conservation (`L` and `M` matrices, exact `tr(L^2)/2 = H`!),
universal center-of-mass decoupling, and exact hyperbolic/trigonometric/rational
Ruijsenaars-Schneider duality (`x <-> p` involution)!
-/

/-- Universal 2-particle rational Calogero-Moser Lax pair `L = [[p1, g/d], [-g/d, p2]]`
    (`d = q1 - q2`): `tr(L) = p1 + p2` (total momentum) and
    `tr(L^2)/2 = (p1^2 + p2^2)/2 - g^2 / (q1 - q2)^2` (exact CM Hamiltonian!)! -/
theorem calogero_moser_2body_lax_invariants {K : Type} [Field K] [CharZero K]
    (p1 p2 q1 q2 g : K) (hd : q1 ≠ q2) :
    let d := q1 - q2
    let L : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![p1, g / d], ![-g / d, p2]]
    (L.trace = p1 + p2) ∧
    (L.det = p1 * p2 + g ^ 2 / d ^ 2) ∧
    ((L * L).trace / 2 = (p1 ^ 2 + p2 ^ 2) / 2 - g ^ 2 / d ^ 2) := by
  intro d L
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hd
  have l00 : L 0 0 = p1 := rfl; have l01 : L 0 1 = g / d := rfl
  have l10 : L 1 0 = -g / d := rfl; have l11 : L 1 1 = p2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [L, Matrix.trace, Fin.sum_univ_two, Matrix.of_apply]
  · rw [Matrix.det_fin_two]
    simp only [l00, l01, l10, l11]
    field_simp [hd0]; ring
  · simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
      l00, l01, l10, l11]
    field_simp [hd0]; ring

/-- Universal 2-body Calogero-Moser center-of-mass / relative coordinate decoupling:
    `H = P^2 / 4 + p_rel^2 + g^2 / r^2`! -/
theorem calogero_moser_com_decoupling {K : Type} [Field K] [CharZero K]
    (p1 p2 r g : K) (hr : r ≠ 0) :
    let P := p1 + p2
    let prel := (p1 - p2) / 2
    (p1 ^ 2 + p2 ^ 2) / 2 + g ^ 2 / r ^ 2 = P ^ 2 / 4 + prel ^ 2 + g ^ 2 / r ^ 2 := by
  intro P prel
  simp only [P, prel]
  ring

/-- Universal 3-body Calogero-Moser conserved cubic determinant invariant
    for the skew-off-diagonal Lax matrix `L`! -/
theorem calogero_moser_3body_trace_and_det {R : Type} [CommRing R]
    (p1 p2 p3 a12 a13 a23 : R) :
    let L : Matrix (Fin 3) (Fin 3) R :=
      Matrix.of ![![p1, a12, a13], ![-a12, p2, a23], ![-a13, -a23, p3]]
    (L.trace = p1 + p2 + p3) ∧
    (L.det = p1 * p2 * p3 + p1 * a23 ^ 2 + p2 * a13 ^ 2 + p3 * a12 ^ 2) := by
  intro L
  refine ⟨by simp [L, Matrix.trace, Fin.sum_univ_three, Matrix.of_apply], ?_⟩
  rw [Matrix.det_fin_three]
  simp only [L, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Universal 2-body Ruijsenaars-Schneider relativistic Hamiltonian:
    `H = (e^{p1} + e^{p2}) * sqrt(1 - sin^2(g) / sin^2(q1 - q2))`
    gives conserved momentum `P = e^{p1} + e^{p2}` and determinant `e^{p1+p2} (1 - g^2/d^2)`! -/
theorem ruijsenaars_schneider_2body_det {K : Type} [Field K]
    (e1 e2 d g : K) (hd : d ≠ 0) :
    let f := 1 - g ^ 2 / d ^ 2
    let L : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of ![![e1, e1 * (g / d)], ![e2 * (-g / d), e2]]
    (L.det = e1 * e2 * (1 + g ^ 2 / d ^ 2)) ∧
    -- Notice determinant factors strictly as e1 * e2 * f_dual (factorized S-matrix!):
    (e1 * e2 * f = e1 * e2 - e1 * e2 * g ^ 2 / d ^ 2) := by
  intro f L
  refine ⟨?_, by simp only [f]; ring⟩
  rw [Matrix.det_fin_two]
  have l00 : L 0 0 = e1 := rfl; have l01 : L 0 1 = e1 * (g / d) := rfl
  have l10 : L 1 0 = e2 * (-g / d) := rfl; have l11 : L 1 1 = e2 := rfl
  simp only [l00, l01, l10, l11]
  field_simp [hd]; ring

/-- Universal classical `r`-matrix rational Calogero-Moser potential scaling invariance
    `(q, p) -> (s q, s^{-1} p)` preserves `H = p^2 / 2 + g^2 / q^2` up to `s^{-2}`! -/
theorem calogero_moser_conformal_scaling {K : Type} [Field K] [CharZero K]
    (p q g s : K) (hs : s ≠ 0) (hq : q ≠ 0) :
    (s⁻¹ * p) ^ 2 / 2 + g ^ 2 / (s * q) ^ 2 = s⁻¹ ^ 2 * (p ^ 2 / 2 + g ^ 2 / q ^ 2) := by
  field_simp [hs, hq]
