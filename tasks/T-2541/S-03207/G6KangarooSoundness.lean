import Mathlib

/-!
# T-2541 (R55.1): G_6-Orbit Pollard-Kangaroo Collision Soundness and Finite-Width `(6*C(t+2,2)+1)/W` Bound

Standalone Lean 4 + Mathlib formalization over any prime-order `j = 0` CM elliptic-curve group
`[AddCommGroup G]` with generator `P : G` (`r • P = 0`, `P ≠ 0`, prime `r ≡ 1 (mod 3)`),
and order-6 automorphism group `G_6 = {±1, ±φ, ±φ^2}` (`φ P = [lam]P`, `lam^2 + lam + 1 = 0`):

1. **Prime-Order `j = 0` Group & Order-6 Automorphism Scalar Group `G_6`**:
   - `ecMul` scalar laws, trivial kernel, injectivity,
   - `g6Units lam = {1, -1, lam, -lam, lam^2, -(lam^2)}`, exact cardinality `g6Units_card` (`= 6`),
     `g6Units_pow_six` (`u^6 = 1 ∧ u ≠ 0`), and closure under inversion `g6Units_inv_mem`,
   - `glv_phi_ecMul` (`φ ([a]P) = [a * lam]P`) and `glv_phi_sq_ecMul` (`φ (φ ([a]P)) = [a * lam^2]P`).
2. **Exact `G_6`-Orbit Pollard-Kangaroo Collision Extraction Across All 6 Automorphisms**:
   - `G6Auto` (`id`, `neg`, `phi`, `negPhi`, `phiSq`, `negPhiSq`),
   - `g6Auto_apply_ecMul`: `g.apply φ ([a]P) = [g.zeta lam * a]P`,
   - `g6_kangaroo_collision_point`: `g.apply φ ([a]P) = Q + [b]P → [g.zeta lam * a - b]P = Q`,
   - `g6_kangaroo_collision_recovery`: `g.apply φ ([a]P) = [n_true]P + [b]P → g.zeta lam * a - b = n_true`,
   - `g6_kangaroo_reverse_collision_recovery`: `g.apply φ (Q + [b]P) = [a]P → (g.zeta lam)⁻¹ * a - b = n_true`,
   - `g6_kangaroo_all_six_cases`: explicit 6-way extraction across `+1, -1, +φ, -φ, +φ^2, -φ^2`.
3. **Finite-Width `G_6`-Reduced Query Bound `(6 * C(t + 2, 2) + 1) / W` & `Ω(sqrt(W / 6))` Barrier**:
   - `intervalSecrets_card`: contiguous width-`W` interval in `ZMod r` has exact size `W` for `W ≤ r`,
   - `g6_pair_collision_card_le_six`: each nontrivial `G_6` handle pair collides on `≤ 6` secrets,
   - `g6_kangaroo_finite_width_bound`: `|Win| / W ≤ (6 * C(t + 2, 2) + 1) / W` in `ℚ`,
   - `g6_kangaroo_query_barrier`: advantage `≥ 1/2` forces `W ≤ 6 * (t + 2)^2 + 2`.

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace G6KangarooSoundness

open Finset

-- ============================================================================
-- Section 1: Prime-Order j = 0 Group & Order-6 Automorphism Scalar Group G_6
-- ============================================================================

section GroupAndG6

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  simp [ecMul, ZMod.val_one]

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  simp only [ecMul, ZMod.val_mul]
  rw [nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -ecMul a Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord, ecMul_neg Q hord, ← sub_eq_add_neg]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      simp [ecMul]
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-- Every prime `r ≡ 1 (mod 3)` satisfies `r ≥ 7`. -/
theorem prime_ge_seven_of_mod_three_eq_one (hmod : r % 3 = 1) : 7 ≤ r := by
  have hp : r.Prime := Fact.out
  by_contra hlt
  have hle : r ≤ 6 := by omega
  interval_cases r <;> first | exact absurd hp (by decide) | exact absurd hmod (by decide)

theorem two_ne_zero_of_mod_three_eq_one (hmod : r % 3 = 1) : (2 : ZMod r) ≠ 0 := by
  have h7 := prime_ge_seven_of_mod_three_eq_one (r := r) hmod
  intro h0
  have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

theorem three_ne_zero_of_mod_three_eq_one (hmod : r % 3 = 1) : (3 : ZMod r) ≠ 0 := by
  have h7 := prime_ge_seven_of_mod_three_eq_one (r := r) hmod
  intro h0
  have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h0)
  have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

theorem lam_cube_eq_one (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) : lam ^ 3 = 1 := by
  linear_combination (lam - 1) * hpoly

theorem lam_ne_zero (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) : lam ≠ 0 := by
  intro h0; rw [h0] at hpoly; simp at hpoly

/-- The 6-element scalar group `G_6 = {1, -1, lam, -lam, lam^2, -lam^2}` in `ZMod r`. -/
def g6Units (lam : ZMod r) : Finset (ZMod r) :=
  {1, -1, lam, -lam, lam ^ 2, -(lam ^ 2)}

/-- **Exact Cardinality `|G_6| = 6`** for prime `r ≡ 1 (mod 3)` and `lam^2 + lam + 1 = 0`. -/
theorem g6Units_card (hmod : r % 3 = 1) (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) :
    (g6Units lam).card = 6 := by
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_of_mod_three_eq_one hmod
  have h3 : (3 : ZMod r) ≠ 0 := three_ne_zero_of_mod_three_eq_one hmod
  have hlam0 : lam ≠ 0 := lam_ne_zero lam hpoly
  have h1_n1 : (1 : ZMod r) ≠ -1 := fun h => h2 (by linear_combination h)
  have h1_l : (1 : ZMod r) ≠ lam := by
    intro h; rw [← h] at hpoly; exact h3 (by linear_combination hpoly)
  have h1_nl : (1 : ZMod r) ≠ -lam := by
    intro h; have hl : lam = -1 := by linear_combination h
    rw [hl] at hpoly; exact one_ne_zero (by linear_combination hpoly)
  have h1_l2 : (1 : ZMod r) ≠ lam ^ 2 := by
    intro h; have hl : lam = -2 := by linear_combination hpoly + h
    rw [hl] at h; exact h3 (by linear_combination -h)
  have h1_nl2 : (1 : ZMod r) ≠ -(lam ^ 2) := fun h => hlam0 (by linear_combination hpoly - h)
  have hn1_l : (-1 : ZMod r) ≠ lam := fun h => h1_nl (by linear_combination -h)
  have hn1_nl : (-1 : ZMod r) ≠ -lam := fun h => h1_l (by linear_combination -h)
  have hn1_l2 : (-1 : ZMod r) ≠ lam ^ 2 := fun h => h1_nl2 (by linear_combination -h)
  have hn1_nl2 : (-1 : ZMod r) ≠ -(lam ^ 2) := fun h => h1_l2 (by linear_combination -h)
  have hl_nl : lam ≠ -lam := fun h => h2 (by
    have h2l : (2 : ZMod r) * lam = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2l).resolve_right hlam0)
  have hl_l2 : lam ≠ lam ^ 2 := fun h => h1_l (by
    have hmul : lam * (1 - lam) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hlam0))
  have hl_nl2 : lam ≠ -(lam ^ 2) := fun h => zero_ne_one (by linear_combination -hpoly + h)
  have hnl_l2 : -lam ≠ lam ^ 2 := fun h => hl_nl2 (by linear_combination -h)
  have hnl_nl2 : -lam ≠ -(lam ^ 2) := fun h => hl_l2 (by linear_combination -h)
  have hl2_nl2 : lam ^ 2 ≠ -(lam ^ 2) := fun h => h2 (by
    have h2l2 : (2 : ZMod r) * (lam * lam) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2l2).resolve_right (mul_ne_zero hlam0 hlam0))
  unfold g6Units
  rw [Finset.card_insert_of_notMem (by simp [h1_n1, h1_l, h1_nl, h1_l2, h1_nl2])]
  rw [Finset.card_insert_of_notMem (by simp [hn1_l, hn1_nl, hn1_l2, hn1_nl2])]
  rw [Finset.card_insert_of_notMem (by simp [hl_nl, hl_l2, hl_nl2])]
  rw [Finset.card_insert_of_notMem (by simp [hnl_l2, hnl_nl2])]
  rw [Finset.card_insert_of_notMem (by simp [hl2_nl2])]
  rw [Finset.card_singleton]

/-- Every `u ∈ G_6` satisfies `u^6 = 1` and `u ≠ 0`. -/
theorem g6Units_pow_six (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0)
    (u : ZMod r) (hu : u ∈ g6Units lam) : u ^ 6 = 1 ∧ u ≠ 0 := by
  have h3 : lam ^ 3 = 1 := lam_cube_eq_one lam hpoly
  have hpow : u ^ 6 = 1 := by
    unfold g6Units at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu | hu | hu <;> rw [hu]
    · ring
    · ring
    · calc lam ^ 6 = (lam ^ 3) ^ 2 := by ring
        _ = 1 := by rw [h3]; ring
    · calc (-lam) ^ 6 = (lam ^ 3) ^ 2 := by ring
        _ = 1 := by rw [h3]; ring
    · calc (lam ^ 2) ^ 6 = (lam ^ 3) ^ 4 := by ring
        _ = 1 := by rw [h3]; ring
    · calc (-(lam ^ 2)) ^ 6 = (lam ^ 3) ^ 4 := by ring
        _ = 1 := by rw [h3]; ring
  refine ⟨hpow, ?_⟩
  intro h0; rw [h0] at hpow; simp at hpow

/-- `G_6` is closed under multiplicative inversion (`u ∈ G_6 → u⁻¹ ∈ G_6`). -/
theorem g6Units_inv_mem (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0)
    (u : ZMod r) (hu : u ∈ g6Units lam) : u⁻¹ ∈ g6Units lam := by
  have h3 : lam ^ 3 = 1 := lam_cube_eq_one lam hpoly
  have hlam0 : lam ≠ 0 := lam_ne_zero lam hpoly
  have hlinv : lam⁻¹ = lam ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    calc lam * lam ^ 2 = lam ^ 3 := by ring
      _ = 1 := h3
  have hl2inv : (lam ^ 2)⁻¹ = lam := by
    apply inv_eq_of_mul_eq_one_right
    calc lam ^ 2 * lam = lam ^ 3 := by ring
      _ = 1 := h3
  unfold g6Units at hu ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
  rcases hu with hu | hu | hu | hu | hu | hu <;> rw [hu]
  · left; simp
  · right; left; simp
  · right; right; right; right; left; exact hlinv
  · right; right; right; right; right; rw [inv_neg, hlinv]
  · right; right; left; exact hl2inv
  · right; right; right; left; rw [inv_neg, hl2inv]

/-- `j = 0` endomorphism action on `[a]P`: `φ ([a]P) = [lam * a]P`. -/
theorem glv_phi_ecMul (P : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (a : ZMod r) :
    φ (ecMul a P) = ecMul (lam * a) P := by
  change φ (a.val • P) = ecMul (lam * a) P
  rw [map_nsmul, hφP]
  change ecMul a (ecMul lam P) = ecMul (lam * a) P
  rw [← ecMul_mul P hordP a lam, mul_comm]

/-- Squared endomorphism action on `[a]P`: `φ (φ ([a]P)) = [lam^2 * a]P`. -/
theorem glv_phi_sq_ecMul (P : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (a : ZMod r) :
    φ (φ (ecMul a P)) = ecMul (lam ^ 2 * a) P := by
  rw [glv_phi_ecMul P hordP φ lam hφP a, glv_phi_ecMul P hordP φ lam hφP (lam * a)]
  congr 1; ring

end GroupAndG6

-- ============================================================================
-- Section 2: Exact G_6-Orbit Pollard-Kangaroo Collision Extraction (All 6 Cases)
-- ============================================================================

section G6KangarooCollision

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Enumeration of all 6 automorphisms in `G_6 = {+1, -1, +φ, -φ, +φ^2, -φ^2}`. -/
inductive G6Auto : Type
  | id : G6Auto
  | neg : G6Auto
  | phi : G6Auto
  | negPhi : G6Auto
  | phiSq : G6Auto
  | negPhiSq : G6Auto
  deriving DecidableEq

/-- Group action of each `g : G6Auto` on a curve point `X : G`. -/
def G6Auto.apply (φ : G →+ G) : G6Auto → G → G
  | .id, X => X
  | .neg, X => -X
  | .phi, X => φ X
  | .negPhi, X => -(φ X)
  | .phiSq, X => φ (φ X)
  | .negPhiSq, X => -(φ (φ X))

/-- Explicit sixth root of unity `ζ ∈ G_6 ⊂ ZMod r` corresponding to each `g : G6Auto`. -/
def G6Auto.zeta (lam : ZMod r) : G6Auto → ZMod r
  | .id => 1
  | .neg => -1
  | .phi => lam
  | .negPhi => -lam
  | .phiSq => lam ^ 2
  | .negPhiSq => -(lam ^ 2)

/-- Every `G6Auto.zeta lam` lies in `g6Units lam` and satisfies `ζ^6 = 1`. -/
theorem g6Auto_zeta_mem (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) (g : G6Auto) :
    g.zeta lam ∈ g6Units lam ∧ (g.zeta lam) ^ 6 = 1 := by
  have hmem : g.zeta lam ∈ g6Units lam := by
    cases g <;> simp [G6Auto.zeta, g6Units]
  exact ⟨hmem, (g6Units_pow_six lam hpoly _ hmem).1⟩

/-- Every `G_6` automorphism acts as scalar multiplication by its explicit sixth root `g.zeta lam`. -/
theorem g6Auto_apply_ecMul (P : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (g : G6Auto) (a : ZMod r) :
    g.apply φ (ecMul a P) = ecMul (g.zeta lam * a) P := by
  cases g
  · simp [G6Auto.apply, G6Auto.zeta]
  · simp only [G6Auto.apply, G6Auto.zeta, neg_one_mul, ecMul_neg P hordP]
  · exact glv_phi_ecMul P hordP φ lam hφP a
  · simp only [G6Auto.apply, G6Auto.zeta, neg_mul]
    rw [glv_phi_ecMul P hordP φ lam hφP a, ecMul_neg P hordP]
  · exact glv_phi_sq_ecMul P hordP φ lam hφP a
  · simp only [G6Auto.apply, G6Auto.zeta, neg_mul]
    rw [glv_phi_sq_ecMul P hordP φ lam hφP a, ecMul_neg P hordP]

/-- **`G_6`-Orbit Pollard-Kangaroo Collision Soundness (Point Certificate)**:
    If tame walk `[a]P` collides modulo ANY `g ∈ G_6` with wild walk `Q + [b]P`, i.e.,
    `g.apply φ ([a]P) = Q + [b]P`, then `n = g.zeta lam * a - b (mod r)` solves `[n]P = Q`! -/
theorem g6_kangaroo_collision_point (P Q : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (hpoly : lam ^ 2 + lam + 1 = 0)
    (g : G6Auto) (a b : ZMod r)
    (hcoll : g.apply φ (ecMul a P) = Q + ecMul b P) :
    ecMul (g.zeta lam * a - b) P = Q ∧ g.zeta lam ∈ g6Units lam ∧ (g.zeta lam) ^ 6 = 1 := by
  rw [g6Auto_apply_ecMul P hordP φ lam hφP g a] at hcoll
  have hpt : ecMul (g.zeta lam * a - b) P = Q := by
    rw [ecMul_sub P hordP, hcoll, add_sub_cancel_right]
  have ⟨hmem, h6⟩ := g6Auto_zeta_mem lam hpoly g
  exact ⟨hpt, hmem, h6⟩

/-- **`G_6`-Orbit Pollard-Kangaroo Exact Secret Recovery**:
    If `Q = [n_true]P` and tame walk `[a]P` collides modulo `g ∈ G_6` with wild walk `Q + [b]P`,
    then `g.zeta lam * a - b = n_true` in `ZMod r`! -/
theorem g6_kangaroo_collision_recovery (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (φ : G →+ G) (lam : ZMod r) (hφP : φ P = ecMul lam P) (hpoly : lam ^ 2 + lam + 1 = 0)
    (g : G6Auto) (n_true a b : ZMod r)
    (hcoll : g.apply φ (ecMul a P) = ecMul n_true P + ecMul b P) :
    g.zeta lam * a - b = n_true := by
  have hpt := (g6_kangaroo_collision_point P (ecMul n_true P) hordP φ lam hφP hpoly g a b hcoll).1
  exact ecMul_injective P hordP hP hpt

/-- **Reverse-Orientation `G_6`-Orbit Kangaroo Recovery**:
    If `g ∈ G_6` is applied to the wild walk (`g.apply φ (Q + [b]P) = [a]P`), then
    `ζ := (g.zeta lam)⁻¹ ∈ G_6` satisfies `n_true = ζ * a - b` and `[ζ * a - b]P = Q`! -/
theorem g6_kangaroo_reverse_collision_recovery (P : G) (hordP : r • P = 0) (hP : P ≠ 0)
    (φ : G →+ G) (lam : ZMod r) (hφP : φ P = ecMul lam P) (hpoly : lam ^ 2 + lam + 1 = 0)
    (g : G6Auto) (n_true a b : ZMod r)
    (hcoll : g.apply φ (ecMul n_true P + ecMul b P) = ecMul a P) :
    let ζ := (g.zeta lam)⁻¹
    ζ ∈ g6Units lam ∧ ζ * a - b = n_true ∧ ecMul (ζ * a - b) P = ecMul n_true P := by
  have hmem := (g6Auto_zeta_mem lam hpoly g).1
  have hne : g.zeta lam ≠ 0 := (g6Units_pow_six lam hpoly _ hmem).2
  have hinv_mem : (g.zeta lam)⁻¹ ∈ g6Units lam := g6Units_inv_mem lam hpoly _ hmem
  rw [← ecMul_add P hordP, g6Auto_apply_ecMul P hordP φ lam hφP g (n_true + b)] at hcoll
  have hsc := ecMul_injective P hordP hP hcoll
  have hnb : n_true + b = (g.zeta lam)⁻¹ * a := by
    calc n_true + b = (g.zeta lam)⁻¹ * (g.zeta lam * (n_true + b)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (g.zeta lam)⁻¹ * a := by rw [hsc]
  have hn : (g.zeta lam)⁻¹ * a - b = n_true := by linear_combination -hnb
  exact ⟨hinv_mem, hn, by rw [hn]⟩

/-- **Explicit Six-Way Automorphism Extraction (`+1, -1, +φ, -φ, +φ^2, -φ^2`)**:
    Explicitly states the exact recovery formula `n = ζ * a - b` for each of the 6 elements of `G_6`. -/
theorem g6_kangaroo_all_six_cases (P Q : G) (hordP : r • P = 0) (φ : G →+ G) (lam : ZMod r)
    (hφP : φ P = ecMul lam P) (hpoly : lam ^ 2 + lam + 1 = 0) (a b : ZMod r) :
    (ecMul a P = Q + ecMul b P → ecMul (a - b) P = Q) ∧
    (-(ecMul a P) = Q + ecMul b P → ecMul (-a - b) P = Q) ∧
    (φ (ecMul a P) = Q + ecMul b P → ecMul (lam * a - b) P = Q) ∧
    (-(φ (ecMul a P)) = Q + ecMul b P → ecMul (-lam * a - b) P = Q) ∧
    (φ (φ (ecMul a P)) = Q + ecMul b P → ecMul (lam ^ 2 * a - b) P = Q) ∧
    (-(φ (φ (ecMul a P))) = Q + ecMul b P → ecMul (-(lam ^ 2) * a - b) P = Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simpa [G6Auto.zeta] using
      (g6_kangaroo_collision_point P Q hordP φ lam hφP hpoly .id a b h).1
  · intro h; simpa [G6Auto.zeta] using
      (g6_kangaroo_collision_point P Q hordP φ lam hφP hpoly .neg a b h).1
  · intro h; exact (g6_kangaroo_collision_point P Q hordP φ lam hφP hpoly .phi a b h).1
  · intro h; simpa [G6Auto.zeta] using
      (g6_kangaroo_collision_point P Q hordP φ lam hφP hpoly .negPhi a b h).1
  · intro h; exact (g6_kangaroo_collision_point P Q hordP φ lam hφP hpoly .phiSq a b h).1
  · intro h; exact (g6_kangaroo_collision_point P Q hordP φ lam hφP hpoly .negPhiSq a b h).1

end G6KangarooCollision

-- ============================================================================
-- Section 3: Finite-Width G_6-Reduced Query Bound (6*C(t+2,2) + 1) / W
-- ============================================================================

section FiniteWidthBound

variable {r : ℕ} [Fact r.Prime]

/-- Contiguous width-`W` interval of secrets `{lo, lo+1, ..., lo+W-1}` inside `ZMod r`. -/
def intervalSecrets (lo : ZMod r) (W : ℕ) : Finset (ZMod r) :=
  (Finset.range W).image (fun k : ℕ => lo + (k : ZMod r))

/-- For any `W ≤ r`, `intervalSecrets lo W` has exact cardinality `W`. -/
theorem intervalSecrets_card (lo : ZMod r) (W : ℕ) (hWr : W ≤ r) :
    (intervalSecrets lo W).card = W := by
  unfold intervalSecrets
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have hcast : (a : ZMod r) = (b : ZMod r) := add_left_cancel hab
  have hmod : a % r = b % r := by
    have hval := congrArg ZMod.val hcast
    simpa [ZMod.val_natCast] using hval
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le ha hWr), Nat.mod_eq_of_lt (lt_of_lt_of_le hb hWr)] at hmod

/-- Each nontrivial `G_6` handle pair `(a1, b1), (a2, b2)` (`∀ u ∈ G_6, u * b1 ≠ b2`) collides on
    at most `6` secrets in `I ⊆ ZMod r`. -/
theorem g6_pair_collision_card_le_six (hmod : r % 3 = 1) (lam : ZMod r)
    (hpoly : lam ^ 2 + lam + 1 = 0) (I : Finset (ZMod r)) (a1 b1 a2 b2 : ZMod r)
    (hnt : ∀ u ∈ g6Units lam, u * b1 ≠ b2) :
    (I.filter (fun n : ZMod r => ∃ u ∈ g6Units lam, u * (a1 + b1 * n) = a2 + b2 * n)).card ≤ 6 := by
  have hsub :
      I.filter (fun n : ZMod r => ∃ u ∈ g6Units lam, u * (a1 + b1 * n) = a2 + b2 * n) ⊆
      (g6Units lam).biUnion (fun u =>
        I.filter (fun n : ZMod r => u * (a1 + b1 * n) = a2 + b2 * n)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    rcases hn.2 with ⟨u, hu, heq⟩
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hn.1, heq⟩⟩
  have hper : ∀ u ∈ g6Units lam,
      (I.filter (fun n : ZMod r => u * (a1 + b1 * n) = a2 + b2 * n)).card ≤ 1 := by
    intro u hu
    have hcoeff : u * b1 - b2 ≠ 0 := sub_ne_zero.mpr (hnt u hu)
    apply Finset.card_le_one.mpr
    intro n1 h1 n2 h2
    simp only [Finset.mem_filter] at h1 h2
    have hmul : (u * b1 - b2) * (n1 - n2) = 0 := by linear_combination h1.2 - h2.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoeff)
  calc (I.filter (fun n : ZMod r => ∃ u ∈ g6Units lam, u * (a1 + b1 * n) = a2 + b2 * n)).card
      ≤ ((g6Units lam).biUnion (fun u =>
          I.filter (fun n : ZMod r => u * (a1 + b1 * n) = a2 + b2 * n))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ g6Units lam,
          (I.filter (fun n : ZMod r => u * (a1 + b1 * n) = a2 + b2 * n)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ g6Units lam, 1 := Finset.sum_le_sum (fun u hu => hper u hu)
    _ = 6 := by simp [g6Units_card hmod lam hpoly]

/-- **Finite-Width `G_6`-Reduced Query Bound `(6 * C(t + 2, 2) + 1) / W`**:
    For any prime `r ≡ 1 (mod 3)`, any width-`W` secret set `I ⊆ ZMod r` (`I.card = W`, `0 < W`),
    and any `t`-query generic adversary (`M = C(t + 2, 2)` nontrivial `G_6` handle pairs plus 1
    blind guess `n_guess`), the success probability satisfies
    `|Win| / W ≤ (6 * C(t + 2, 2) + 1) / W` in `ℚ`! -/
theorem g6_kangaroo_finite_width_bound (hmod : r % 3 = 1) (lam : ZMod r)
    (hpoly : lam ^ 2 + lam + 1 = 0) (I : Finset (ZMod r)) (W t : ℕ)
    (hW : I.card = W) (hWpos : 0 < W)
    (a1 b1 a2 b2 : Fin ((t + 2).choose 2) → ZMod r)
    (hnt : ∀ j u, u ∈ g6Units lam → u * b1 j ≠ b2 j) (n_guess : ZMod r) :
    let Win := I.filter (fun n : ZMod r =>
      n = n_guess ∨
      ∃ j : Fin ((t + 2).choose 2), ∃ u ∈ g6Units lam, u * (a1 j + b1 j * n) = a2 j + b2 j * n)
    (Win.card : ℚ) / (I.card : ℚ) ≤
    ((6 * (t + 2).choose 2 + 1 : ℕ) : ℚ) / (W : ℚ) := by
  intro Win
  have hW_pos_q : (0 : ℚ) < (W : ℚ) := Nat.cast_pos.mpr hWpos
  have hsub : Win ⊆ I.filter (fun n => n = n_guess) ∪
      Finset.univ.biUnion (fun j : Fin ((t + 2).choose 2) =>
        I.filter (fun n => ∃ u ∈ g6Units lam, u * (a1 j + b1 j * n) = a2 j + b2 j * n)) := by
    intro n hn
    simp only [Win, Finset.mem_filter] at hn
    rcases hn.2 with hEq | ⟨j, hj⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, hEq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hn.1, hj⟩⟩)
  have hguess : (I.filter (fun n : ZMod r => n = n_guess)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact hx.2.trans hy.2.symm
  have hwin_le : Win.card ≤ 6 * (t + 2).choose 2 + 1 := by
    calc Win.card
        ≤ (I.filter (fun n => n = n_guess) ∪
            Finset.univ.biUnion (fun j : Fin ((t + 2).choose 2) =>
              I.filter (fun n => ∃ u ∈ g6Units lam,
                u * (a1 j + b1 j * n) = a2 j + b2 j * n))).card := Finset.card_le_card hsub
      _ ≤ (I.filter (fun n => n = n_guess)).card +
            (Finset.univ.biUnion (fun j : Fin ((t + 2).choose 2) =>
              I.filter (fun n => ∃ u ∈ g6Units lam,
                u * (a1 j + b1 j * n) = a2 j + b2 j * n))).card := Finset.card_union_le _ _
      _ ≤ 1 + ∑ j : Fin ((t + 2).choose 2),
            (I.filter (fun n => ∃ u ∈ g6Units lam,
              u * (a1 j + b1 j * n) = a2 j + b2 j * n)).card :=
            Nat.add_le_add hguess Finset.card_biUnion_le
      _ ≤ 1 + ∑ _j : Fin ((t + 2).choose 2), 6 := by
            apply Nat.add_le_add_left
            exact Finset.sum_le_sum (fun j _ =>
              g6_pair_collision_card_le_six hmod lam hpoly I (a1 j) (b1 j) (a2 j) (b2 j) (hnt j))
      _ = 6 * (t + 2).choose 2 + 1 := by simp [mul_comm, add_comm]
  rw [hW]
  have hq : (Win.card : ℚ) ≤ ((6 * (t + 2).choose 2 + 1 : ℕ) : ℚ) := by exact_mod_cast hwin_le
  exact div_le_div_of_nonneg_right hq (le_of_lt hW_pos_q)

omit [Fact r.Prime] in
/-- **Finite-Width `Ω(sqrt(W / 6))` Query-Barrier Corollary**:
    Whenever `(6 * C(t + 2, 2) + 1) / W ≥ 1 / 2` (`W > 0`), we have `W ≤ 6 * (t + 2)^2 + 2`. -/
theorem g6_kangaroo_query_barrier (W t : ℕ) (hWpos : 0 < W)
    (hadv : (1 / 2 : ℚ) ≤ ((6 * (t + 2).choose 2 + 1 : ℕ) : ℚ) / (W : ℚ)) :
    W ≤ 6 * (t + 2) ^ 2 + 2 := by
  have hW_pos_q : (0 : ℚ) < (W : ℚ) := Nat.cast_pos.mpr hWpos
  have hmul := (le_div_iff₀ hW_pos_q).mp hadv
  have hq : (W : ℚ) ≤ ((12 * (t + 2).choose 2 + 2 : ℕ) : ℚ) := by
    push_cast at hmul ⊢
    linarith
  have hnat : W ≤ 12 * (t + 2).choose 2 + 2 := by exact_mod_cast hq
  have hch : 2 * (t + 2).choose 2 ≤ (t + 2) ^ 2 := by
    have h2 : 2 * (t + 2).choose 2 = (t + 2) * (t + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (t + 2) |>.two_dvd)
    have hle_sq : (t + 2) * (t + 1) ≤ (t + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  omega

end FiniteWidthBound

end G6KangarooSoundness
