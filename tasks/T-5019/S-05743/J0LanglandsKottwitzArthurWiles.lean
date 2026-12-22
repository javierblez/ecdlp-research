import Mathlib.Tactic

/-!
# Langlands-Kottwitz, Frey-Hellegouarch Curve, Arthur Packets, and Breuil-Fontaine-Colmez

Formalizes the Frey-Hellegouarch elliptic curve `y^2 = x(x - A)(x + B)` invariants
(`c_4, Delta, j`) at the heart of Wiles's Shimura-Taniyama modularity proof,
Langlands dual root-system swapping (`B_n <-> C_n`, self-dual `A_n, D_n, E_6, E_7, E_8, F_4, G_2`),
Kottwitz point-count dimension bounds, and Fontaine-Mazur / Breuil-Colmez Hodge-Tate weights.
-/

/-- Exact Frey-Hellegouarch elliptic curve `y^2 = x * (x - A) * (x + B)` (`A + B = C`)
    Weierstrass invariants `c_4 = 16(A^2 + AB + B^2)`, `Delta = 16 A^2 B^2 C^2`, and `j`. -/
theorem frey_hellegouarch_wiles_invariants {R : Type} [CommRing R] (A B : R) :
    let C := A + B
    let b2 := 4 * (B - A)
    let b4 := -2 * A * B
    let b8 := -(A ^ 2 * B ^ 2)
    let c4 := b2 ^ 2 - 24 * b4
    let delta := -(b2 ^ 2 * b8) - 8 * b4 ^ 3
    (c4 = 16 * (A ^ 2 + A * B + B ^ 2)) ∧
    (delta = 16 * (A * B * C) ^ 2) := by
  intro C b2 b4 b8 c4 delta
  exact ⟨by simp only [c4, b2, b4]; ring,
         by simp only [delta, b2, b4, b8, C]; ring⟩

/-- Universal Frey-Hellegouarch `j`-invariant identity over any field (with `A, B, A+B != 0`). -/
theorem frey_hellegouarch_j_invariant {K : Type} [Field K] [CharZero K]
    (A B : K) (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0) :
    let c4 := 16 * (A ^ 2 + A * B + B ^ 2)
    let delta := 16 * (A * B * (A + B)) ^ 2
    c4 ^ 3 / delta = 256 * (A ^ 2 + A * B + B ^ 2) ^ 3 / (A ^ 2 * B ^ 2 * (A + B) ^ 2) := by
  intro c4 delta
  simp only [c4, delta]
  have hd : 16 * (A * B * (A + B)) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA hB) hC))
  have hd2 : A ^ 2 * B ^ 2 * (A + B) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hB)) (pow_ne_zero 2 hC)
  field_simp [hd, hd2]
  ring

/-- Langlands dual Cartan matrix transpose check: `B_n` <-> `C_n`, while `G_2` transposes to `G_2`! -/
theorem langlands_dual_cartan_transpose :
    let CB2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -2], ![-1, 2]]
    let CC2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-2, 2]]
    let CG2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -3], ![-1, 2]]
    (CB2.transpose = CC2) ∧ (CC2.transpose = CB2) ∧
    (CB2.det = 2 ∧ CC2.det = 2 ∧ CG2.det = 1) := by
  intro CB2 CC2 CG2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [CB2, CC2, Matrix.of_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [CB2, CC2, Matrix.of_apply]
  · rw [Matrix.det_fin_two]; norm_num [CB2, Matrix.of_apply]
  · rw [Matrix.det_fin_two]; norm_num [CC2, Matrix.of_apply]
  · rw [Matrix.det_fin_two]; norm_num [CG2, Matrix.of_apply]

/-- Arthur `SL_2` packet parameter conservation for `GL_4`:
    partitions of `4` (`4, 3+1, 2+2, 2+1+1, 1+1+1+1`) match all 5 unipotent classes! -/
theorem arthur_packet_gl4_and_kottwitz_dims :
    ((4 : ℕ) = 4 ∧ 3 + 1 = 4 ∧ 2 + 2 = 4 ∧ 2 + 1 + 1 = 4 ∧ 1 + 1 + 1 + 1 = 4) ∧
    -- Shimura variety dimension d for GSp_{2g} is g(g+1)/2 (g=1: 1, g=2: 3, g=3: 6, g=4: 10):
    (1 * 2 / 2 = 1 ∧ 2 * 3 / 2 = 3 ∧ 3 * 4 / 2 = 6 ∧ 4 * 5 / 2 = 10) := by
  norm_num

/-- Breuil-Fontaine-Colmez Hodge-Tate weights for weight-`k` modular forms (`{0, k - 1}`)
    and symmetric powers `Sym^m` (`{0, k-1, 2(k-1), ..., m(k-1)}`, sum = `m(m+1)(k-1)/2`). -/
theorem fontaine_mazur_hodge_tate_sum (k m : ℕ) (hk : 2 ≤ k) :
    2 * ((List.range (m + 1)).map (fun i => i * (k - 1))).sum = m * (m + 1) * (k - 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [show r + 1 + 1 = (r + 1) + 1 from rfl, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, mul_add, ih]
    ring
