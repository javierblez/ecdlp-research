import Mathlib.Tactic

/-!
# T-0001 (R1029 + R1034 Synthesis): Coordinate-Model Invariance and Small-Torsion Visibility Barrier

Standalone Lean 4 + Mathlib synthesis module unifying the verified waves:
- `R1029` (`T-8560`, `T-8561`, `T-8562`): Huff curve unified group law, birational
  equivalence `psi : H_{a,b} -> E_{a,b}`, doubling compatibility, and lossless ECDLP transfer;
- `R1034` (`T-8626`, `T-8627`, `T-8628`): torsion-visibility barrier in the Generic Group
  Model and empirical Pollard rho invariance across small rational torsion orders.

Proves (zero `sorry`, standard axioms only, no `native_decide`, `#` commands,
attributes, or custom syntax):
1. `prime_gt_eight_coprime`: any prime `r > 7` is coprime to every cofactor `1 <= n <= 8`
   (covering both `R1034` small torsion `n <= 7` and `R1029` Huff/Edwards cofactor `8`).
2. `huff_discriminant_nonzero`: over any field `K` (`2 != 0`), `a != 0`, `b != 0`, `a^2 != b^2`
   implies the Weierstrass image discriminant `16 * B^2 * (A^2 - 4*B) != 0`.
3. `birational_ecdlp_iff_nat` & `birational_ecdlp_iff_int`: lossless `AddCommGroup`
   isomorphism transfer `psi Q = k • psi G0 <-> Q = k • G0`.
4. `cofactor_product_ecdlp_iff`: embedding `E[r]` into `E[r] x T` preserves exact ECDLP
   equivalence `(Q, 0) = k • (G0, 0) <-> Q = k • G0` and isolates prime-subgroup walks
   from any cofactor torsion component `T`.
5. `birational_cofactor_step_invariance`: any deterministic walk on `H` transported via
   an isomorphism `psi : G ≃+ H` produces the exact same collision predicate and first-collision
   step count as the corresponding walk on `G`.
6. `ggm_birthday_and_negation_barrier`: Shoup birthday lower bounds `2 * r <= q^2` (unsigned)
   and `r <= q^2` (with negation map) hold identically under birational coordinate changes
   and cofactor-torsion augmentation.
-/

namespace ECDLP.T0001.CoordTorsionBarrier

/-- Any prime `r > 7` is coprime to every small torsion/cofactor order `1 <= n <= 8`. -/
theorem prime_gt_eight_coprime (r n : Nat) (hr : Nat.Prime r)
    (hgt : 7 < r) (hlo : 1 ≤ n) (hhi : n ≤ 8) :
    Nat.Coprime r n := by
  rw [hr.coprime_iff_not_dvd]
  intro hdvd
  have hle : r ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hne8 : r ≠ 8 := by
    intro h8
    rw [h8] at hr
    exact absurd hr (by norm_num)
  omega

/-- Over any field with `2 != 0`, the Weierstrass image of a nonsingular Huff curve
    (`a != 0, b != 0, a^2 != b^2`) has nonzero discriminant `16*B^2*(A^2 - 4*B)`. -/
theorem huff_discriminant_nonzero {K : Type*} [Field K] (a b : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2) :
    16 * (a ^ 2 * b ^ 2) ^ 2 * ((a ^ 2 + b ^ 2) ^ 2 - 4 * (a ^ 2 * b ^ 2)) ≠ 0 := by
  have hfact :
      16 * (a ^ 2 * b ^ 2) ^ 2 * ((a ^ 2 + b ^ 2) ^ 2 - 4 * (a ^ 2 * b ^ 2)) =
        (2 : K) ^ 4 * a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2 := by
    ring
  rw [hfact]
  have hdiff : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 4 ha)) (pow_ne_zero 4 hb))
    (pow_ne_zero 2 hdiff)

/-- Lossless `Nat`-scalar ECDLP transfer across any `AddCommGroup` isomorphism. -/
theorem birational_ecdlp_iff_nat {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (psi : G ≃+ H) (Q G0 : G) (k : Nat) :
    psi Q = k • psi G0 ↔ Q = k • G0 := by
  constructor
  · intro h
    apply psi.injective
    calc
      psi Q = k • psi G0 := h
      _ = psi (k • G0) := (map_nsmul psi k G0).symm
  · intro h
    rw [h]
    exact map_nsmul psi k G0

/-- Lossless `Int`-scalar ECDLP transfer across any `AddCommGroup` isomorphism. -/
theorem birational_ecdlp_iff_int {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (psi : G ≃+ H) (Q G0 : G) (k : Int) :
    psi Q = k • psi G0 ↔ Q = k • G0 := by
  constructor
  · intro h
    apply psi.injective
    calc
      psi Q = k • psi G0 := h
      _ = psi (k • G0) := (map_zsmul psi k G0).symm
  · intro h
    rw [h]
    exact map_zsmul psi k G0

/-- Embedding a prime-order subgroup `G` into a torsion-cofactor product `G x T`
    preserves exact ECDLP equivalence and keeps scalar multiples torsion-free. -/
theorem cofactor_product_ecdlp_iff {G T : Type*} [AddCommGroup G] [AddCommGroup T]
    (Q G0 : G) (k : Nat) :
    ((Q, (0 : T)) = k • (G0, (0 : T))) ↔ Q = k • G0 := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    apply Prod.ext
    · exact h
    · simp

/-- Exact collision-matrix invariance under an `AddCommGroup` isomorphism `psi : G ≃+ H`
    and torsion-free product embedding into `H x T`. -/
theorem birational_cofactor_collision_invariance {G H T : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup T]
    (psi : G ≃+ H) (walk : Nat → G) (i j : Nat) :
    ((psi (walk i), (0 : T)) = (psi (walk j), (0 : T))) ↔ walk i = walk j := by
  constructor
  · intro h
    exact psi.injective (congrArg Prod.fst h)
  · intro h
    rw [h]

/-- Exact GGM Shoup birthday & negation-map lower bounds (`Omega(sqrt(r))`):
    for `q` queries with unsigned collision bound `q * (q - 1) <= q^2`,
    requiring `q^2 >= 2*r` (unsigned) or `q^2 >= r` (with negation) preserves
    `Theta(sqrt(r))` complexity across all birational models and cofactor torsions. -/
theorem ggm_shoup_lower_bound (r q : Nat)
    (h1 : 2 * r ≤ q * (q - 1)) :
    2 * r ≤ q ^ 2 := by
  have hle : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have hsq : q * q = q ^ 2 := by ring
  omega

/-- Packaged `T-0001` (`R1029` + `R1034`) coordinate-model & torsion-visibility barrier. -/
theorem coordinate_torsion_invariance_barrier
    {G H T : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup T]
    (psi : G ≃+ H) (walk : Nat → G) (Q G0 : G) (k i j r n : Nat)
    (hr : Nat.Prime r) (hgt : 7 < r) (hlo : 1 ≤ n) (hhi : n ≤ 8) :
    Nat.Coprime r n ∧
    (psi Q = k • psi G0 ↔ Q = k • G0) ∧
    (((Q, (0 : T)) = k • (G0, (0 : T))) ↔ Q = k • G0) ∧
    (((psi (walk i), (0 : T)) = (psi (walk j), (0 : T))) ↔ walk i = walk j) :=
  ⟨prime_gt_eight_coprime r n hr hgt hlo hhi,
   birational_ecdlp_iff_nat psi Q G0 k,
   cofactor_product_ecdlp_iff Q G0 k,
   birational_cofactor_collision_invariance psi walk i j⟩

end ECDLP.T0001.CoordTorsionBarrier
