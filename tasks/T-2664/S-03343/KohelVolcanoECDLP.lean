import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Kohel (1996) `l`-Isogeny Volcano Structure & ECDLP Volcano-Transfer Invariance

Standalone Lean 4 + Mathlib formalization for `T-2664` (`D-07`):
1. Endomorphism-order discriminant conductor arithmetic:
   - Frobenius discriminant `Delta_pi = t^2 - 4p = v^2 * D_K`,
   - Volcano height `h = padicValNat l v`,
   - Level-by-level conductor `v_i = v / l^(h - i)` (`0 <= i <= h`),
   - Crater maximality (`¬ l ∣ v_0`), step scaling `v_{i+1} = l * v_i`,
     crater-to-floor index `v_h = v_0 * l^h`, and discriminant scaling
     `Delta_{i+1} = l^2 * Delta_i`.
2. Exact Kohel `(l + 1)`-degree partition & volcano vertex counts:
   - Splitting types `inert` (`chi = -1`), `ramified` (`chi = 0`), `split` (`chi = +1`),
   - Exact geometric partition `asc(i) + horiz(chi, i) + descGeom(l, chi, i) = l + 1`,
   - Exact `F_p`-rational degree theorems at crater (`i = 0`), interior (`0 < i < h`),
     floor (`i = h >= 1` -> degree `1`), and height-0 crater-only (`h = 0` -> `1 + chi`),
   - Exact vertex counts at depth `i` and closed-form geometric total volcano size.
3. Prime-order group `l`-isogeny transport & inductive `k`-step volcano-path ECDLP equivalence:
   - Dual-isogeny composition `phiHat ∘ phi = [l]` and `phi ∘ phiHat = [l]`,
   - Exact scaled dual inverse `[(l : ZMod r)⁻¹] ∘ phiHat` and bijectivity when `Nat.Coprime l r`,
   - Exact bidirectional ECDLP equivalence `[n]P = Q ↔ [n](phi P) = phi Q`,
   - Inductive heterogeneous `k`-step `l`-isogeny volcano walk `IsogenyWalk`, proving
     `walk.dualEval (walk.eval X) = [l^k]X`, exact dual recovery, and exact `k`-step
     ECDLP transfer invariance `[n]P = Q ↔ [n](walk.eval P) = walk.eval Q`.
-/

namespace KohelVolcanoECDLP

open scoped BigOperators

/-! ## Part 1: Endomorphism-Order Discriminant & Conductor Valuation -/

section DiscriminantAndConductor

/-- Frobenius endomorphism discriminant `Delta_pi = t^2 - 4p`. -/
def frobeniusDisc (t p : ℤ) : ℤ :=
  t ^ 2 - 4 * p

/-- Order discriminant `v^2 * D_K` for conductor `v` and fundamental discriminant `D_K`. -/
def orderDisc (D_K : ℤ) (v : ℕ) : ℤ :=
  (v : ℤ) ^ 2 * D_K

/-- Volcano height `h = v_l(v)` (the `l`-adic valuation of the conductor `v`). -/
noncomputable def volcanoHeight (l v : ℕ) : ℕ :=
  padicValNat l v

/-- Conductor at volcano depth `i` (`i = 0` crater, `i = h` floor): `v / l^(h - i)`. -/
noncomputable def levelConductor (l v i : ℕ) : ℕ :=
  v / l ^ (volcanoHeight l v - i)

/-- Discriminant of the endomorphism order at depth `i`. -/
noncomputable def levelDisc (D_K : ℤ) (l v i : ℕ) : ℤ :=
  orderDisc D_K (levelConductor l v i)

/-- For a prime `l`, `volcanoHeight l v` equals the prime factorization exponent `v.factorization l`. -/
theorem volcanoHeight_eq_factorization {l : ℕ} [Fact l.Prime] (v : ℕ) :
    volcanoHeight l v = v.factorization l := by
  unfold volcanoHeight
  have hp : l.Prime := Fact.out
  by_cases hv : v = 0
  · subst hv
    simp [padicValNat]
  · have hmul : padicValNat l v = multiplicity l v := by
      simp [padicValNat]
    rw [hmul]
    apply le_antisymm
    · rw [← hp.pow_dvd_iff_le_factorization hv, multiplicity_dvd_iff]
      right
      exact le_rfl
    · have h : l ^ v.factorization l ∣ v := Nat.ordProj_dvd v l
      rw [multiplicity_dvd_iff] at h
      omega

/-- `l^h` divides the conductor `v`. -/
theorem volcanoHeight_pow_dvd {l : ℕ} [Fact l.Prime] (v : ℕ) :
    l ^ volcanoHeight l v ∣ v := by
  rw [volcanoHeight_eq_factorization]
  exact Nat.ordProj_dvd v l

/-- For a prime `l` and nonzero `v`, `l^(h + 1)` does not divide `v`. -/
theorem volcanoHeight_pow_succ_not_dvd {l v : ℕ} [Fact l.Prime] (hv : v ≠ 0) :
    ¬ l ^ (volcanoHeight l v + 1) ∣ v := by
  rw [volcanoHeight_eq_factorization, (Fact.out : l.Prime).pow_dvd_iff_le_factorization hv]
  omega

/-- The crater conductor `v_0 = v / l^h` is not divisible by `l` (maximal at `l`). -/
theorem crater_conductor_not_dvd {l v : ℕ} [Fact l.Prime] (hv : v ≠ 0) :
    ¬ l ∣ levelConductor l v 0 := by
  intro hdvd
  unfold levelConductor at hdvd
  simp only [Nat.sub_zero] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hmul : v = l ^ volcanoHeight l v * (v / l ^ volcanoHeight l v) :=
    (Nat.mul_div_cancel' (volcanoHeight_pow_dvd (l := l) v)).symm
  have hdvd_succ : l ^ (volcanoHeight l v + 1) ∣ v := by
    refine ⟨k, ?_⟩
    calc
      v = l ^ volcanoHeight l v * (v / l ^ volcanoHeight l v) := hmul
      _ = l ^ volcanoHeight l v * (l * k) := by rw [hk]
      _ = l ^ (volcanoHeight l v + 1) * k := by rw [pow_succ]; ring
  exact volcanoHeight_pow_succ_not_dvd hv hdvd_succ

/-- Floor conductor at depth `i = h` equals `v`. -/
theorem levelConductor_floor (l v : ℕ) :
    levelConductor l v (volcanoHeight l v) = v := by
  unfold levelConductor
  simp

/-- Level conductor satisfies `v_i = v_0 * l^i` for every depth `0 <= i <= h`. -/
theorem levelConductor_eq_mul_pow {l v i : ℕ} [Fact l.Prime] (hi : i ≤ volcanoHeight l v) :
    levelConductor l v i = levelConductor l v 0 * l ^ i := by
  have hl : 0 < l := (Fact.out : l.Prime).pos
  unfold levelConductor
  simp only [Nat.sub_zero]
  set h := volcanoHeight l v
  have hdvd : l ^ h ∣ v := volcanoHeight_pow_dvd (l := l) v
  rcases hdvd with ⟨q, hq⟩
  have hpow_pos : 0 < l ^ h := pow_pos hl h
  have hpow_sub_pos : 0 < l ^ (h - i) := pow_pos hl (h - i)
  have hsplit : l ^ h = l ^ (h - i) * l ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hq0 : v / l ^ h = q := by
    rw [hq, Nat.mul_div_cancel_left q hpow_pos]
  have hrewrite : v = l ^ (h - i) * (q * l ^ i) := by
    rw [hq, hsplit]
    ring
  have hqi : v / l ^ (h - i) = q * l ^ i := by
    rw [hrewrite, Nat.mul_div_cancel_left (q * l ^ i) hpow_sub_pos]
  rw [hq0, hqi]

/-- Stepping down one level multiplies the conductor by `l`: `v_{i+1} = l * v_i`. -/
theorem levelConductor_step {l v i : ℕ} [Fact l.Prime] (hi : i < volcanoHeight l v) :
    levelConductor l v (i + 1) = l * levelConductor l v i := by
  rw [levelConductor_eq_mul_pow (Nat.le_of_lt hi),
    levelConductor_eq_mul_pow (Nat.succ_le_of_lt hi), pow_succ]
  ring

/-- Crater-to-floor index identity `[O_0 : O_h] = l^h`: `v = v_0 * l^h`. -/
theorem crater_to_floor_index {l v : ℕ} [Fact l.Prime] :
    v = levelConductor l v 0 * l ^ volcanoHeight l v := by
  have h := levelConductor_eq_mul_pow (l := l) (v := v) (le_refl (volcanoHeight l v))
  rw [levelConductor_floor] at h
  exact h

/-- Stepping down one level multiplies the order discriminant by `l^2`:
`Delta_{i+1} = l^2 * Delta_i`. -/
theorem levelDisc_step {l v i : ℕ} [Fact l.Prime] (D_K : ℤ) (hi : i < volcanoHeight l v) :
    levelDisc D_K l v (i + 1) = (l : ℤ) ^ 2 * levelDisc D_K l v i := by
  unfold levelDisc orderDisc
  rw [levelConductor_step hi, Nat.cast_mul]
  ring

/-- Floor discriminant equals the Frobenius discriminant `t^2 - 4p`. -/
theorem levelDisc_floor_eq_frobenius {l v : ℕ} {t p D_K : ℤ}
    (hFrob : frobeniusDisc t p = orderDisc D_K v) :
    levelDisc D_K l v (volcanoHeight l v) = frobeniusDisc t p := by
  unfold levelDisc
  rw [levelConductor_floor, hFrob]

/-- Multiplying the conductor by prime `l` increases volcano height by `1`. -/
theorem volcanoHeight_mul_prime {l v : ℕ} [Fact l.Prime] (hv : v ≠ 0) :
    volcanoHeight l (l * v) = volcanoHeight l v + 1 := by
  have hp : l.Prime := Fact.out
  simp only [volcanoHeight_eq_factorization, Nat.factorization_mul hp.ne_zero hv,
    Finsupp.add_apply, hp.factorization_self, add_comm]

end DiscriminantAndConductor

/-! ## Part 2: Exact Kohel `(l + 1)`-Degree Partition & Volcano Vertex Counts -/

section KohelDegreePartition

/-- Quadratic splitting behavior of `l` in the maximal order `O_K` (`chi = (D_K / l)`). -/
inductive SplittingType where
  | inert
  | ramified
  | split
  deriving DecidableEq

/-- Integer Legendre/Kronecker symbol value `chi ∈ {-1, 0, 1}`. -/
def SplittingType.symbol : SplittingType → ℤ
  | .inert => -1
  | .ramified => 0
  | .split => 1

/-- Number of horizontal crater edges `1 + chi ∈ {0, 1, 2}`. -/
def SplittingType.craterHorizDeg : SplittingType → ℕ
  | .inert => 0
  | .ramified => 1
  | .split => 2

/-- Cast relation `(craterHorizDeg chi : ℤ) = 1 + chi.symbol`. -/
theorem SplittingType.craterHorizDeg_cast (chi : SplittingType) :
    (chi.craterHorizDeg : ℤ) = 1 + chi.symbol := by
  cases chi <;> rfl

/-- Crater horizontal degree is always at most `2`. -/
theorem SplittingType.craterHorizDeg_le_two (chi : SplittingType) :
    chi.craterHorizDeg ≤ 2 := by
  cases chi <;> decide

/-- Ascending `l`-isogeny count at depth `i`: `0` at crater, `1` below crater. -/
def kohelAsc (i : ℕ) : ℕ :=
  if i = 0 then 0 else 1

/-- Horizontal `l`-isogeny count at depth `i`: `1 + chi` at crater, `0` below crater. -/
def kohelHoriz (chi : SplittingType) (i : ℕ) : ℕ :=
  if i = 0 then chi.craterHorizDeg else 0

/-- Geometric descending `l`-isogeny count (over `F_pbar`) at depth `i`:
`l - chi` at crater, `l` below crater. -/
def kohelDescGeom (l : ℕ) (chi : SplittingType) (i : ℕ) : ℕ :=
  if i = 0 then l + 1 - chi.craterHorizDeg else l

/-- `F_p`-rational descending `l`-isogeny count at depth `i` in a volcano of height `h`. -/
def kohelDescRat (l : ℕ) (chi : SplittingType) (h i : ℕ) : ℕ :=
  if i < h then kohelDescGeom l chi i else 0

/-- Non-rational (`F_pbar \ F_p`) descending `l`-isogenies at depth `i` (all occur at the floor). -/
def kohelDescNonRat (l : ℕ) (chi : SplittingType) (h i : ℕ) : ℕ :=
  if i < h then 0 else kohelDescGeom l chi i

/-- Exact geometric Kohel `(l + 1)`-degree partition for every `l ≥ 2`, splitting type `chi`,
and level `i`: `asc(i) + horiz(chi, i) + descGeom(l, chi, i) = l + 1`. -/
theorem kohel_geom_degree_partition {l : ℕ} (hl : 2 ≤ l) (chi : SplittingType) (i : ℕ) :
    kohelAsc i + kohelHoriz chi i + kohelDescGeom l chi i = l + 1 := by
  unfold kohelAsc kohelHoriz kohelDescGeom
  split_ifs with hi
  · have hle : chi.craterHorizDeg ≤ l + 1 :=
      le_trans chi.craterHorizDeg_le_two (by omega)
    omega
  · omega

/-- Exact partition of all `l + 1` geometric `l`-isogenies into `F_p`-rational and non-rational edges. -/
theorem kohel_rat_nonrat_partition {l : ℕ} (hl : 2 ≤ l) (chi : SplittingType) (h i : ℕ) :
    kohelAsc i + kohelHoriz chi i + kohelDescRat l chi h i + kohelDescNonRat l chi h i = l + 1 := by
  have hsplit :
      kohelDescRat l chi h i + kohelDescNonRat l chi h i = kohelDescGeom l chi i := by
    unfold kohelDescRat kohelDescNonRat
    split_ifs <;> omega
  have hgeom := kohel_geom_degree_partition hl chi i
  omega

/-- At the crater (`i = 0`) of any multi-level volcano (`h ≥ 1`), all `l + 1` edges are `F_p`-rational. -/
theorem kohel_crater_rat_deg {l h : ℕ} (hl : 2 ≤ l) (hh : 1 ≤ h) (chi : SplittingType) :
    kohelAsc 0 + kohelHoriz chi 0 + kohelDescRat l chi h 0 = l + 1 := by
  have hlt : 0 < h := hh
  have hnr : kohelDescNonRat l chi h 0 = 0 := by
    unfold kohelDescNonRat
    simp [hlt]
  have hfull := kohel_rat_nonrat_partition hl chi h 0
  omega

/-- At any strict interior level (`0 < i < h`), the `F_p`-rational degree is `1 + 0 + l = l + 1`. -/
theorem kohel_interior_rat_deg {l h i : ℕ} (hl : 2 ≤ l) (hi0 : 0 < i) (hih : i < h)
    (chi : SplittingType) :
    kohelAsc i + kohelHoriz chi i + kohelDescRat l chi h i = l + 1 := by
  have hnr : kohelDescNonRat l chi h i = 0 := by
    unfold kohelDescNonRat
    simp [hih]
  have hfull := kohel_rat_nonrat_partition hl chi h i
  have hasc : kohelAsc i = 1 := by unfold kohelAsc; simp [Nat.ne_of_gt hi0]
  have hhor : kohelHoriz chi i = 0 := by unfold kohelHoriz; simp [Nat.ne_of_gt hi0]
  omega

/-- At the floor (`i = h ≥ 1`), there is exactly `1` `F_p`-rational `l`-isogeny (the unique ascending edge). -/
theorem kohel_floor_rat_deg {l h : ℕ} (hh : 1 ≤ h) (chi : SplittingType) :
    kohelAsc h + kohelHoriz chi h + kohelDescRat l chi h h = 1 := by
  have hne : h ≠ 0 := by omega
  unfold kohelAsc kohelHoriz kohelDescRat
  simp [hne]

/-- When volcano height `h = 0` (crater = floor), the `F_p`-rational degree equals `1 + chi`. -/
theorem kohel_height_zero_rat_deg (l : ℕ) (chi : SplittingType) :
    kohelAsc 0 + kohelHoriz chi 0 + kohelDescRat l chi 0 0 = chi.craterHorizDeg := by
  unfold kohelAsc kohelHoriz kohelDescRat
  simp

/-- Exact number of vertices at depth `i` in a volcano with crater size `c`. -/
def volcanoLevelSize (c l : ℕ) (chi : SplittingType) : ℕ → ℕ
  | 0 => c
  | i + 1 => c * (l + 1 - chi.craterHorizDeg) * l ^ i

/-- Depth-1 vertex count equals `c * descGeom(l, chi, 0)`. -/
theorem volcanoLevelSize_one (c l : ℕ) (chi : SplittingType) :
    volcanoLevelSize c l chi 1 = c * kohelDescGeom l chi 0 := by
  unfold volcanoLevelSize kohelDescGeom
  simp

/-- Below depth 1, each level grows by exact factor `l`. -/
theorem volcanoLevelSize_succ_pos (c l : ℕ) (chi : SplittingType) (i : ℕ) :
    volcanoLevelSize c l chi (i + 2) = volcanoLevelSize c l chi (i + 1) * l := by
  simp only [volcanoLevelSize, pow_succ]
  ring

/-- Closed-form geometric sum for total volcano vertex count across depths `0..h`. -/
theorem volcano_total_vertices_eq (c l h : ℕ) (hl : 2 ≤ l) (chi : SplittingType) :
    (l - 1) * (∑ i ∈ Finset.range (h + 1), volcanoLevelSize c l chi i) =
      c * (l - 1) + c * (l + 1 - chi.craterHorizDeg) * (l ^ h - 1) := by
  induction h with
  | zero =>
      simp [volcanoLevelSize, mul_comm]
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [volcanoLevelSize]
      have hpow_ge : 1 ≤ l ^ k := Nat.one_le_pow k l (by omega)
      have hpow_succ_ge : 1 ≤ l ^ (k + 1) := Nat.one_le_pow (k + 1) l (by omega)
      have hl1 : 1 ≤ l := by omega
      zify [hl1, hpow_ge, hpow_succ_ge]
      ring

end KohelDegreePartition

/-! ## Part 3: Prime-Order Group `l`-Isogeny Transport & Inductive `k`-Step ECDLP Equivalence -/

section IsogenyECDLPTransport

/-- Additive prime-order elliptic-curve subgroup `G` of prime order `r` generated by `P`. -/
class PrimeOrderECGroup (G : Type*) [AddCommGroup G] (r : ℕ) where
  prime_r : Nat.Prime r
  gen : G
  order_gen : addOrderOf gen = r
  generated : ∀ Q : G, ∃ a : ZMod r, a.val • gen = Q

/-- Scalar multiplication `[a]Q` by `a : ZMod r`. -/
def ecMul {G : Type*} [AddCommGroup G] {r : ℕ} (a : ZMod r) (Q : G) : G :=
  a.val • Q

/-- Helper: every point in a `PrimeOrderECGroup G r` is annihilated by `r`. -/
theorem ec_r_nsmul_eq_zero {G : Type*} [AddCommGroup G] (r : ℕ) [PrimeOrderECGroup G r]
    (Q : G) : r • Q = 0 := by
  rcases PrimeOrderECGroup.generated (r := r) Q with ⟨a, rfl⟩
  have hgen : r • (PrimeOrderECGroup.gen (G := G) (r := r)) = 0 := by
    have h0 := addOrderOf_nsmul_eq_zero (PrimeOrderECGroup.gen (G := G) (r := r))
    rwa [PrimeOrderECGroup.order_gen (G := G) (r := r)] at h0
  rw [smul_comm, hgen, smul_zero]

/-- `n • Q` depends only on `(n : ZMod r)`. -/
theorem nsmul_eq_ecMul_cast {G : Type*} [AddCommGroup G] (r : ℕ) [PrimeOrderECGroup G r]
    (n : ℕ) (Q : G) : n • Q = ecMul (n : ZMod r) Q := by
  have : NeZero r := ⟨(PrimeOrderECGroup.prime_r (G := G) (r := r)).ne_zero⟩
  unfold ecMul
  rw [ZMod.val_natCast]
  have hdiv : r * (n / r) + n % r = n := Nat.div_add_mod n r
  have hmul : (r * (n / r)) • Q = (n / r) • (r • Q) :=
    mul_nsmul Q r (n / r)
  calc
    n • Q = (r * (n / r) + n % r) • Q := by rw [hdiv]
    _ = (r * (n / r)) • Q + (n % r) • Q := add_nsmul _ _ _
    _ = (n / r) • (r • Q) + (n % r) • Q := by rw [hmul]
    _ = (n % r) • Q := by rw [ec_r_nsmul_eq_zero r Q, smul_zero, zero_add]

/-- Scalar multiplication is associative: `[a]([b]Q) = [a * b]Q`. -/
theorem ecMul_mul {G : Type*} [AddCommGroup G] {r : ℕ} [PrimeOrderECGroup G r]
    (a b : ZMod r) (Q : G) :
    ecMul a (ecMul b Q) = ecMul (a * b) Q := by
  have : NeZero r := ⟨(PrimeOrderECGroup.prime_r (G := G) (r := r)).ne_zero⟩
  change a.val • (b.val • Q) = ecMul (a * b) Q
  rw [← mul_nsmul, mul_comm, nsmul_eq_ecMul_cast r, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- `[1]Q = Q` in a prime-order group. -/
theorem ecMul_one {G : Type*} [AddCommGroup G] {r : ℕ} [PrimeOrderECGroup G r]
    (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (PrimeOrderECGroup.prime_r (G := G) (r := r)).one_lt
  have : Fact (1 < r) := ⟨hr⟩
  unfold ecMul
  rw [ZMod.val_one, one_nsmul]

/-- An `l`-isogeny between additive groups `G₁` and `G₂` equipped with its dual `phiHat`
satisfying `phiHat ∘ phi = [l]` and `phi ∘ phiHat = [l]`. -/
structure PrimeDegreeIsogeny (G₁ G₂ : Type*) [AddCommGroup G₁] [AddCommGroup G₂] (l : ℕ) where
  phi : G₁ →+ G₂
  phiHat : G₂ →+ G₁
  dual_comp : ∀ P : G₁, phiHat (phi P) = l • P
  comp_dual : ∀ Q : G₂, phi (phiHat Q) = l • Q

/-- Any additive homomorphism commutes with `ecMul`. -/
theorem addMonoidHom_ecMul {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {r : ℕ}
    (f : G₁ →+ G₂) (a : ZMod r) (P : G₁) :
    f (ecMul a P) = ecMul a (f P) := by
  unfold ecMul
  exact map_nsmul f a.val P

/-- `phi` commutes with scalar multiplication `ecMul`. -/
theorem isogeny_map_ecMul {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {r l : ℕ}
    (iso : PrimeDegreeIsogeny G₁ G₂ l) (a : ZMod r) (P : G₁) :
    iso.phi (ecMul a P) = ecMul a (iso.phi P) :=
  addMonoidHom_ecMul iso.phi a P

/-- Dual isogeny `phiHat` commutes with scalar multiplication `ecMul`. -/
theorem isogeny_dual_map_ecMul {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {r l : ℕ}
    (iso : PrimeDegreeIsogeny G₁ G₂ l) (a : ZMod r) (Q : G₂) :
    iso.phiHat (ecMul a Q) = ecMul a (iso.phiHat Q) :=
  addMonoidHom_ecMul iso.phiHat a Q

/-- Dual recovery in `ZMod r`: `phiHat (phi X) = [l]X`. -/
theorem isogeny_dual_comp_ecMul {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {r l : ℕ}
    [PrimeOrderECGroup G₁ r] (iso : PrimeDegreeIsogeny G₁ G₂ l) (X : G₁) :
    iso.phiHat (iso.phi X) = ecMul (l : ZMod r) X := by
  rw [iso.dual_comp, nsmul_eq_ecMul_cast r]

/-- When `Nat.Coprime l r` and `r` is prime, `(l : ZMod r) ≠ 0`. -/
theorem natCast_ne_zero_of_coprime {r l : ℕ} [Fact r.Prime] (hcop : Nat.Coprime l r) :
    (l : ZMod r) ≠ 0 := by
  intro h0
  have hdvd : r ∣ l := (ZMod.natCast_eq_zero_iff l r).mp h0
  have hle : r ∣ Nat.gcd l r := Nat.dvd_gcd hdvd (dvd_refl r)
  rw [hcop.gcd_eq_one] at hle
  exact (Fact.out : r.Prime).not_dvd_one hle

/-- Left inverse recovery: `[(l : ZMod r)⁻¹] (phiHat (phi X)) = X` when `gcd(l, r) = 1`. -/
theorem isogeny_scaled_dual_left_inv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {r l : ℕ} [PrimeOrderECGroup G₁ r]
    (iso : PrimeDegreeIsogeny G₁ G₂ l) (hcop : Nat.Coprime l r) (X : G₁) :
    ecMul (l : ZMod r)⁻¹ (iso.phiHat (iso.phi X)) = X := by
  have : Fact r.Prime := ⟨PrimeOrderECGroup.prime_r (G := G₁) (r := r)⟩
  have hl_ne : (l : ZMod r) ≠ 0 := natCast_ne_zero_of_coprime hcop
  rw [isogeny_dual_comp_ecMul (r := r), ecMul_mul, inv_mul_cancel₀ hl_ne, ecMul_one]

/-- Right inverse recovery: `phi ([(l : ZMod r)⁻¹] (phiHat Y)) = Y` when `gcd(l, r) = 1`. -/
theorem isogeny_scaled_dual_right_inv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {r l : ℕ} [PrimeOrderECGroup G₂ r]
    (iso : PrimeDegreeIsogeny G₁ G₂ l) (hcop : Nat.Coprime l r) (Y : G₂) :
    iso.phi (ecMul (l : ZMod r)⁻¹ (iso.phiHat Y)) = Y := by
  have : Fact r.Prime := ⟨PrimeOrderECGroup.prime_r (G := G₂) (r := r)⟩
  have hl_ne : (l : ZMod r) ≠ 0 := natCast_ne_zero_of_coprime hcop
  rw [isogeny_map_ecMul, iso.comp_dual, nsmul_eq_ecMul_cast r, ecMul_mul,
    inv_mul_cancel₀ hl_ne, ecMul_one]

/-- An `l`-isogeny with `gcd(l, r) = 1` is injective on a prime-order subgroup. -/
theorem isogeny_injective_of_coprime {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {r l : ℕ} [PrimeOrderECGroup G₁ r]
    (iso : PrimeDegreeIsogeny G₁ G₂ l) (hcop : Nat.Coprime l r) :
    Function.Injective iso.phi := by
  intro X Y hXY
  have h := congrArg (fun Z => ecMul (l : ZMod r)⁻¹ (iso.phiHat Z)) hXY
  simpa only [isogeny_scaled_dual_left_inv iso hcop] using h

/-- An `l`-isogeny with `gcd(l, r) = 1` between prime-order groups is bijective. -/
theorem isogeny_bijective_of_coprime {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {r l : ℕ} [PrimeOrderECGroup G₁ r] [PrimeOrderECGroup G₂ r]
    (iso : PrimeDegreeIsogeny G₁ G₂ l) (hcop : Nat.Coprime l r) :
    Function.Bijective iso.phi := by
  refine ⟨isogeny_injective_of_coprime iso hcop, ?_⟩
  intro Y
  exact ⟨ecMul (l : ZMod r)⁻¹ (iso.phiHat Y), isogeny_scaled_dual_right_inv iso hcop Y⟩

/-- **Exact Single-Step ECDLP Transfer Invariance**:
for any `l`-isogeny with `gcd(l, r) = 1`, `[n]P = Q ↔ [n](phi P) = phi Q`. -/
theorem ecdlp_transfer_equiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {r l : ℕ} [PrimeOrderECGroup G₁ r]
    (iso : PrimeDegreeIsogeny G₁ G₂ l) (hcop : Nat.Coprime l r)
    (n : ZMod r) (P Q : G₁) :
    ecMul n P = Q ↔ ecMul n (iso.phi P) = iso.phi Q := by
  constructor
  · intro h
    rw [← isogeny_map_ecMul, h]
  · intro h
    rw [← isogeny_map_ecMul] at h
    exact isogeny_injective_of_coprime iso hcop h

/-- Composition of an `l₁`-isogeny and an `l₂`-isogeny is an `(l₁ * l₂)`-isogeny. -/
def PrimeDegreeIsogeny.comp {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] {l₁ l₂ : ℕ}
    (iso₂ : PrimeDegreeIsogeny G₂ G₃ l₂) (iso₁ : PrimeDegreeIsogeny G₁ G₂ l₁) :
    PrimeDegreeIsogeny G₁ G₃ (l₁ * l₂) where
  phi := iso₂.phi.comp iso₁.phi
  phiHat := iso₁.phiHat.comp iso₂.phiHat
  dual_comp P := by
    change iso₁.phiHat (iso₂.phiHat (iso₂.phi (iso₁.phi P))) = (l₁ * l₂) • P
    rw [iso₂.dual_comp, map_nsmul, iso₁.dual_comp, ← mul_nsmul]
  comp_dual Q := by
    change iso₂.phi (iso₁.phi (iso₁.phiHat (iso₂.phiHat Q))) = (l₁ * l₂) • Q
    rw [iso₁.comp_dual, map_nsmul, iso₂.comp_dual, ← mul_nsmul, mul_comm]

/-- Bundled additive commutative group object for heterogeneous volcano-walk indexing. -/
structure ECGroupObj where
  carrier : Type
  inst : AddCommGroup carrier

instance (G : ECGroupObj) : AddCommGroup G.carrier := G.inst

/-- Inductive `k`-step `l`-isogeny walk across a heterogeneous chain of elliptic-curve groups. -/
inductive IsogenyWalk (l : ℕ) : ECGroupObj → ECGroupObj → ℕ → Type 1
  | nil (G : ECGroupObj) : IsogenyWalk l G G 0
  | cons {G₁ G₂ G₃ : ECGroupObj} {k : ℕ}
      (step : PrimeDegreeIsogeny G₁.carrier G₂.carrier l)
      (rest : IsogenyWalk l G₂ G₃ k) :
      IsogenyWalk l G₁ G₃ (k + 1)

/-- Forward additive homomorphism of a `k`-step `l`-isogeny volcano walk. -/
def IsogenyWalk.eval {l : ℕ} {G₁ G₂ : ECGroupObj} {k : ℕ} :
    IsogenyWalk l G₁ G₂ k → (G₁.carrier →+ G₂.carrier)
  | .nil G => AddMonoidHom.id G.carrier
  | .cons step rest => rest.eval.comp step.phi

/-- Dual additive homomorphism of a `k`-step `l`-isogeny volcano walk. -/
def IsogenyWalk.dualEval {l : ℕ} {G₁ G₂ : ECGroupObj} {k : ℕ} :
    IsogenyWalk l G₁ G₂ k → (G₂.carrier →+ G₁.carrier)
  | .nil G => AddMonoidHom.id G.carrier
  | .cons step rest => step.phiHat.comp rest.dualEval

/-- Exact `k`-step dual composition identity: `walk.dualEval (walk.eval X) = [l^k]X`. -/
theorem IsogenyWalk.dual_comp {l : ℕ} {G₁ G₂ : ECGroupObj} {k : ℕ}
    (walk : IsogenyWalk l G₁ G₂ k) (X : G₁.carrier) :
    walk.dualEval (walk.eval X) = (l ^ k) • X := by
  induction walk with
  | nil G =>
      simp [IsogenyWalk.eval, IsogenyWalk.dualEval]
  | cons step rest ih =>
      change step.phiHat (rest.dualEval (rest.eval (step.phi X))) = _
      rw [ih, map_nsmul, step.dual_comp, ← mul_nsmul, ← pow_succ']

/-- Exact `k`-step forward-dual composition identity: `walk.eval (walk.dualEval Y) = [l^k]Y`. -/
theorem IsogenyWalk.comp_dual {l : ℕ} {G₁ G₂ : ECGroupObj} {k : ℕ}
    (walk : IsogenyWalk l G₁ G₂ k) (Y : G₂.carrier) :
    walk.eval (walk.dualEval Y) = (l ^ k) • Y := by
  induction walk with
  | nil G =>
      simp [IsogenyWalk.eval, IsogenyWalk.dualEval]
  | cons step rest ih =>
      change rest.eval (step.phi (step.phiHat (rest.dualEval Y))) = _
      rw [step.comp_dual, map_nsmul, ih, ← mul_nsmul, ← pow_succ]

/-- Exact `k`-step scaled dual recovery along any `l`-isogeny volcano walk when `gcd(l, r) = 1`. -/
theorem IsogenyWalk.scaled_dual_recovery {l r k : ℕ} {G₁ G₂ : ECGroupObj}
    [PrimeOrderECGroup G₁.carrier r]
    (walk : IsogenyWalk l G₁ G₂ k) (hcop : Nat.Coprime l r) (X : G₁.carrier) :
    ecMul ((l : ZMod r)⁻¹ ^ k) (walk.dualEval (walk.eval X)) = X := by
  have : Fact r.Prime := ⟨PrimeOrderECGroup.prime_r (G := G₁.carrier) (r := r)⟩
  have hl_ne : (l : ZMod r) ≠ 0 := natCast_ne_zero_of_coprime hcop
  rw [walk.dual_comp, nsmul_eq_ecMul_cast r, ecMul_mul, Nat.cast_pow, ← mul_pow,
    inv_mul_cancel₀ hl_ne, one_pow, ecMul_one]

/-- Every `k`-step `l`-isogeny volcano walk is injective when `gcd(l, r) = 1`. -/
theorem IsogenyWalk.injective_of_coprime {l r k : ℕ} {G₁ G₂ : ECGroupObj}
    [PrimeOrderECGroup G₁.carrier r]
    (walk : IsogenyWalk l G₁ G₂ k) (hcop : Nat.Coprime l r) :
    Function.Injective walk.eval := by
  intro X Y hXY
  have h := congrArg (fun Z => ecMul ((l : ZMod r)⁻¹ ^ k) (walk.dualEval Z)) hXY
  simpa only [walk.scaled_dual_recovery hcop] using h

/-- **Inductive `k`-Step Volcano-Path ECDLP Transfer Invariance**:
across any `k`-step `l`-isogeny path in a volcano with `gcd(l, r) = 1`,
the discrete logarithm problem is preserved identically:
`[n]P = Q ↔ [n](walk.eval P) = walk.eval Q`. -/
theorem IsogenyWalk.ecdlp_walk_equiv {l r k : ℕ} {G₁ G₂ : ECGroupObj}
    [PrimeOrderECGroup G₁.carrier r]
    (walk : IsogenyWalk l G₁ G₂ k) (hcop : Nat.Coprime l r)
    (n : ZMod r) (P Q : G₁.carrier) :
    ecMul n P = Q ↔ ecMul n (walk.eval P) = walk.eval Q := by
  constructor
  · intro h
    rw [← addMonoidHom_ecMul walk.eval, h]
  · intro h
    rw [← addMonoidHom_ecMul walk.eval] at h
    exact walk.injective_of_coprime hcop h

end IsogenyECDLPTransport

end KohelVolcanoECDLP
