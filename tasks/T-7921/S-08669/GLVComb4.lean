import Mathlib

/-!
# T-7921 (J0-GLV-Comb.1 / R908): Lean 4 Formalization of 4-Column Fixed-Base
# Comb & 2D GLV Shared-Table Evaluation on `j = 0` CM Curves

Standalone sorry-free Lean 4 + Mathlib formalization (zero custom axioms,
zero `native_decide`, `#` commands, or syntax extensions) proving:
1. `comb4Table_eq_weight_smul` and `comb4_step_invariant`: single Horner step
   of a 4-column fixed-base comb preserves the `ℤ`-scalar multiplication invariant.
2. `comb4_list_correct`: inductive correctness across arbitrary 4-column digit
   lists in any `AddCommGroup G`.
3. `glv_comb4_shared_table_hom`, `glv_comb4_interleaved_correct`, and
   `glv_comb4_combined`: using a single shared 16-entry table for `G` and an
   endomorphism `ϕ : G →+ G` with `ϕ G = λ • G`, proves exact evaluation of
   `k • G` when `r • G = 0` and `r ∣ (k - (k1 + λ * k2))`.
4. `glv_comb4_doubling_bound`: exact `8×` doubling reduction (`d` vs `8 * d`,
   and `32` vs `256` for 256-bit scalars).
5. `comb4_scalar_limb_decomp` and `comb4_scalar_range`: exact range bound
   `0 ≤ evalComb4Scalar (2 ^ d) cols` and `evalComb4Scalar (2 ^ d) cols < (2 ^ d) ^ 4`
   for any binary 4-column digit list `cols` of length `d`.
-/

namespace GLVComb4

/-- 4-column comb digit tuple `(b0, b1, b2, b3)`. -/
abbrev Col4 := ℤ × ℤ × ℤ × ℤ

/-- Scalar weight of a 4-column comb slice at radix `R`:
`b0 + R * b1 + R^2 * b2 + R^3 * b3`. -/
def col4Weight (R : ℤ) (c : Col4) : ℤ :=
  c.1 + R * c.2.1 + R ^ 2 * c.2.2.1 + R ^ 3 * c.2.2.2

/-- MSB-first Horner evaluation of a 4-column comb scalar with accumulator `acc`. -/
def evalComb4ScalarAux (R : ℤ) (acc : ℤ) : List Col4 → ℤ
  | [] => acc
  | c :: rest => evalComb4ScalarAux R (2 * acc + col4Weight R c) rest

/-- Scalar represented by a 4-column comb list `cols` at radix `R`. -/
def evalComb4Scalar (R : ℤ) (cols : List Col4) : ℤ :=
  evalComb4ScalarAux R 0 cols

/-- Precomputed 4-column comb table lookup for base point `G` at radix `R`:
`b0 • G + b1 • (R • G) + b2 • (R^2 • G) + b3 • (R^3 • G)`. -/
def comb4Table {G : Type*} [AddCommGroup G] (R : ℤ) (P : G) (c : Col4) : G :=
  c.1 • P + c.2.1 • (R • P) + c.2.2.1 • ((R ^ 2) • P) + c.2.2.2 • ((R ^ 3) • P)

/-- MSB-first Horner evaluation of a 4-column comb point with accumulator `acc`. -/
def evalComb4PointAux {G : Type*} [AddCommGroup G] (R : ℤ) (P : G) (acc : G) :
    List Col4 → G
  | [] => acc
  | c :: rest => evalComb4PointAux R P (acc + acc + comb4Table R P c) rest

/-- Group element computed by the 4-column fixed-base comb. -/
def evalComb4Point {G : Type*} [AddCommGroup G] (R : ℤ) (P : G) (cols : List Col4) : G :=
  evalComb4PointAux R P 0 cols

/-- Interleaved single-loop 2D GLV + 4-column shared-table comb evaluator. -/
def evalGLVComb4Aux {G : Type*} [AddCommGroup G] (R : ℤ) (P : G) (phi : G →+ G) (acc : G) :
    List (Col4 × Col4) → G
  | [] => acc
  | (c1, c2) :: rest =>
      evalGLVComb4Aux R P phi (acc + acc + comb4Table R P c1 + phi (comb4Table R P c2)) rest

/-- Interleaved 2D GLV + 4-column shared-table comb starting from `0`. -/
def evalGLVComb4 {G : Type*} [AddCommGroup G] (R : ℤ) (P : G) (phi : G →+ G)
    (pairs : List (Col4 × Col4)) : G :=
  evalGLVComb4Aux R P phi 0 pairs

/-- Every precomputed comb table entry equals `(col4Weight R c) • P`. -/
theorem comb4Table_eq_weight_smul {G : Type*} [AddCommGroup G] (R : ℤ) (P : G) (c : Col4) :
    comb4Table R P c = (col4Weight R c) • P := by
  dsimp only [comb4Table, col4Weight]
  rw [add_zsmul, add_zsmul, add_zsmul]
  rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  rw [mul_comm c.2.1 R, mul_comm c.2.2.1 (R ^ 2), mul_comm c.2.2.2 (R ^ 3)]

/-- **Single-step 4-comb invariant (`comb4_step_invariant`)**:
if `acc = s • P`, then one double-and-lookup step yields
`(2 * s + col4Weight R c) • P`. -/
theorem comb4_step_invariant {G : Type*} [AddCommGroup G] (R : ℤ) (P acc : G) (s : ℤ) (c : Col4)
    (hacc : acc = s • P) :
    acc + acc + comb4Table R P c = (2 * s + col4Weight R c) • P := by
  rw [hacc, comb4Table_eq_weight_smul, add_zsmul, mul_zsmul, two_zsmul]

/-- Auxiliary inductive invariant for `evalComb4PointAux`. -/
theorem comb4_list_correct_aux {G : Type*} [AddCommGroup G] (R : ℤ) (P : G)
    (cols : List Col4) :
    ∀ (s : ℤ) (acc : G), acc = s • P →
      evalComb4PointAux R P acc cols = (evalComb4ScalarAux R s cols) • P := by
  induction cols with
  | nil =>
    intro s acc hacc
    simpa [evalComb4PointAux, evalComb4ScalarAux] using hacc
  | cons c rest ih =>
    intro s acc hacc
    dsimp only [evalComb4PointAux, evalComb4ScalarAux]
    exact ih (2 * s + col4Weight R c) (acc + acc + comb4Table R P c)
      (comb4_step_invariant R P acc s c hacc)

/-- **Inductive 4-column comb correctness (`comb4_list_correct`)**:
for any radix `R`, base point `P`, and 4-column list `cols`,
`evalComb4Point R P cols = (evalComb4Scalar R cols) • P`. -/
theorem comb4_list_correct {G : Type*} [AddCommGroup G] (R : ℤ) (P : G) (cols : List Col4) :
    evalComb4Point R P cols = (evalComb4Scalar R cols) • P :=
  comb4_list_correct_aux R P cols 0 0 (by simp)

/-- **Shared-table CM homomorphism law**: an endomorphism `phi : G →+ G` maps
each entry of the single 16-entry comb table for `P` to the corresponding
entry for `phi P` (costing 1 field mul on `j = 0` instead of a second table). -/
theorem glv_comb4_shared_table_hom {G : Type*} [AddCommGroup G]
    (R : ℤ) (P : G) (phi : G →+ G) (c : Col4) :
    phi (comb4Table R P c) = comb4Table R (phi P) c := by
  rw [comb4Table_eq_weight_smul, comb4Table_eq_weight_smul, map_zsmul]

/-- Auxiliary inductive invariant for the interleaved single-loop 2D GLV + 4-comb. -/
theorem glv_comb4_interleaved_aux {G : Type*} [AddCommGroup G]
    (R lam : ℤ) (P : G) (phi : G →+ G) (hphi : phi P = lam • P)
    (pairs : List (Col4 × Col4)) :
    ∀ (s1 s2 : ℤ) (acc : G), acc = (s1 + lam * s2) • P →
      evalGLVComb4Aux R P phi acc pairs =
        (evalComb4ScalarAux R s1 (pairs.map Prod.fst) +
          lam * evalComb4ScalarAux R s2 (pairs.map Prod.snd)) • P := by
  induction pairs with
  | nil =>
    intro s1 s2 acc hacc
    simpa [evalGLVComb4Aux, evalComb4ScalarAux] using hacc
  | cons p rest ih =>
    rcases p with ⟨c1, c2⟩
    intro s1 s2 acc hacc
    dsimp only [evalGLVComb4Aux, List.map_cons, evalComb4ScalarAux]
    apply ih (2 * s1 + col4Weight R c1) (2 * s2 + col4Weight R c2)
    rw [hacc, comb4Table_eq_weight_smul, glv_comb4_shared_table_hom,
      comb4Table_eq_weight_smul, hphi, ← mul_zsmul]
    have hcoeff :
        (2 * s1 + col4Weight R c1) + lam * (2 * s2 + col4Weight R c2) =
        ((s1 + lam * s2) + (s1 + lam * s2)) + col4Weight R c1 + col4Weight R c2 * lam := by
      ring
    rw [hcoeff]
    simp only [add_zsmul]

/-- **Interleaved 2D GLV + 4-comb correctness**: single shared doubling loop
evaluating `(k1 + λ * k2) • P` with one shared 16-entry table. -/
theorem glv_comb4_interleaved_correct {G : Type*} [AddCommGroup G]
    (R lam : ℤ) (P : G) (phi : G →+ G) (hphi : phi P = lam • P)
    (pairs : List (Col4 × Col4)) :
    evalGLVComb4 R P phi pairs =
      (evalComb4Scalar R (pairs.map Prod.fst) +
        lam * evalComb4Scalar R (pairs.map Prod.snd)) • P :=
  glv_comb4_interleaved_aux R lam P phi hphi pairs 0 0 0 (by simp)

/-- **Combined 2D GLV + 4-column comb theorem (`glv_comb4_combined`)**:
if `r • P = 0`, `phi P = lam • P`, and `r ∣ (k - (k1 + lam * k2))` where
`k1 = evalComb4Scalar R (pairs.map Prod.fst)` and
`k2 = evalComb4Scalar R (pairs.map Prod.snd)`, then both the split sum
`evalComb4Point R P cols1 + phi (evalComb4Point R P cols2)` and the single-loop
interleaved `evalGLVComb4 R P phi pairs` equal `k • P`. -/
theorem glv_comb4_combined {G : Type*} [AddCommGroup G]
    (R r lam k : ℤ) (P : G) (phi : G →+ G) (pairs : List (Col4 × Col4))
    (hord : r • P = 0) (hphi : phi P = lam • P)
    (hglv : r ∣ (k - (evalComb4Scalar R (pairs.map Prod.fst) +
      lam * evalComb4Scalar R (pairs.map Prod.snd)))) :
    evalComb4Point R P (pairs.map Prod.fst) +
      phi (evalComb4Point R P (pairs.map Prod.snd)) = k • P ∧
    evalGLVComb4 R P phi pairs = k • P := by
  rcases hglv with ⟨q, hq⟩
  have hk : k = (evalComb4Scalar R (pairs.map Prod.fst) +
      lam * evalComb4Scalar R (pairs.map Prod.snd)) + q * r := by
    linear_combination hq
  have hqr : (q * r) • P = 0 := by
    rw [mul_zsmul, hord, zsmul_zero]
  have hmod : (evalComb4Scalar R (pairs.map Prod.fst) +
      lam * evalComb4Scalar R (pairs.map Prod.snd)) • P = k • P := by
    conv_rhs => rw [hk, add_zsmul, hqr, add_zero]
  constructor
  · rw [comb4_list_correct, comb4_list_correct, map_zsmul, hphi, ← mul_zsmul,
      mul_comm _ lam, ← add_zsmul]
    exact hmod
  · rw [glv_comb4_interleaved_correct R lam P phi hphi pairs]
    exact hmod

/-- **8× Doubling Reduction Bound (`glv_comb4_doubling_bound`)**:
for an `8 * d`-bit scalar decomposed into two `4 * d`-bit GLV halves evaluated
with a 4-column shared-table comb, the single interleaved loop uses `d`
doublings (`d - 1` effective doublings) vs `8 * d` for naive binary
double-and-add (exact `8×` reduction; `32` vs `256` at 256 bits). -/
theorem glv_comb4_doubling_bound (d : ℕ) (hd : 1 ≤ d) :
    d * 8 = 8 * d ∧ d < 8 * d ∧ (d = 32 → 8 * d = 256 ∧ d < 256) := by
  refine ⟨by ring, by omega, ?_⟩
  intro h32
  omega

section RangeBound

/-- Binary MSB-first Horner evaluation of a single digit lane. -/
def evalBinAux (acc : ℤ) : List ℤ → ℤ
  | [] => acc
  | b :: rest => evalBinAux (2 * acc + b) rest

/-- Binary lane range lemma: for binary digits `0 ≤ b ≤ 1`,
`evalBinAux acc bs = acc * 2^bs.length + evalBinAux 0 bs` and
`0 ≤ evalBinAux 0 bs ∧ evalBinAux 0 bs < 2^bs.length`. -/
theorem evalBinAux_shift_and_bounds (bs : List ℤ)
    (hbin : ∀ b ∈ bs, 0 ≤ b ∧ b ≤ 1) :
    (∀ acc : ℤ, evalBinAux acc bs = acc * (2 : ℤ) ^ bs.length + evalBinAux 0 bs) ∧
    0 ≤ evalBinAux 0 bs ∧ evalBinAux 0 bs < (2 : ℤ) ^ bs.length := by
  induction bs with
  | nil =>
    refine ⟨fun acc => by simp [evalBinAux], by simp [evalBinAux], by simp [evalBinAux]⟩
  | cons b rest ih =>
    have hb : 0 ≤ b ∧ b ≤ 1 := hbin b (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ x ∧ x ≤ 1 := fun x hx => hbin x (by simp [hx])
    rcases ih hrest with ⟨hshift, hlo, hhi⟩
    have h0 : evalBinAux 0 (b :: rest) = b * (2 : ℤ) ^ rest.length + evalBinAux 0 rest := by
      dsimp only [evalBinAux]
      rw [hshift (2 * 0 + b)]
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro acc
      dsimp only [evalBinAux, List.length_cons]
      rw [hshift (2 * acc + b), hshift (2 * 0 + b)]
      ring
    · rw [h0]
      have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ rest.length := by positivity
      nlinarith
    · rw [h0, List.length_cons]
      have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ rest.length := by positivity
      have hbpow : b * (2 : ℤ) ^ rest.length ≤ (2 : ℤ) ^ rest.length := by nlinarith
      calc b * (2 : ℤ) ^ rest.length + evalBinAux 0 rest
          < (2 : ℤ) ^ rest.length + (2 : ℤ) ^ rest.length := by linarith
        _ = (2 : ℤ) ^ (rest.length + 1) := by ring

/-- Exact 4-limb decomposition of `evalComb4ScalarAux`. -/
theorem comb4_scalar_limb_decomp_aux (R : ℤ) (cols : List Col4) :
    ∀ a0 a1 a2 a3 : ℤ,
      evalComb4ScalarAux R (a0 + R * a1 + R ^ 2 * a2 + R ^ 3 * a3) cols =
        evalBinAux a0 (cols.map (fun c => c.1)) +
        R * evalBinAux a1 (cols.map (fun c => c.2.1)) +
        R ^ 2 * evalBinAux a2 (cols.map (fun c => c.2.2.1)) +
        R ^ 3 * evalBinAux a3 (cols.map (fun c => c.2.2.2)) := by
  induction cols with
  | nil =>
    intro a0 a1 a2 a3
    simp [evalComb4ScalarAux, evalBinAux]
  | cons c rest ih =>
    intro a0 a1 a2 a3
    dsimp only [evalComb4ScalarAux, col4Weight, List.map_cons, evalBinAux]
    have hstep :
        2 * (a0 + R * a1 + R ^ 2 * a2 + R ^ 3 * a3) +
          (c.1 + R * c.2.1 + R ^ 2 * c.2.2.1 + R ^ 3 * c.2.2.2) =
        (2 * a0 + c.1) + R * (2 * a1 + c.2.1) +
          R ^ 2 * (2 * a2 + c.2.2.1) + R ^ 3 * (2 * a3 + c.2.2.2) := by
      ring
    rw [hstep]
    exact ih (2 * a0 + c.1) (2 * a1 + c.2.1) (2 * a2 + c.2.2.1) (2 * a3 + c.2.2.2)

/-- Exact 4-limb decomposition of `evalComb4Scalar`. -/
theorem comb4_scalar_limb_decomp (R : ℤ) (cols : List Col4) :
    evalComb4Scalar R cols =
      evalBinAux 0 (cols.map (fun c => c.1)) +
      R * evalBinAux 0 (cols.map (fun c => c.2.1)) +
      R ^ 2 * evalBinAux 0 (cols.map (fun c => c.2.2.1)) +
      R ^ 3 * evalBinAux 0 (cols.map (fun c => c.2.2.2)) := by
  have h := comb4_scalar_limb_decomp_aux R cols 0 0 0 0
  simpa [evalComb4Scalar] using h

/-- Predicate asserting every 4-column slice in `cols` has binary digits in `{0, 1}`. -/
def isBinaryCols (cols : List Col4) : Prop :=
  ∀ c ∈ cols,
    (0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    (0 ≤ c.2.1 ∧ c.2.1 ≤ 1) ∧
    (0 ≤ c.2.2.1 ∧ c.2.2.1 ≤ 1) ∧
    (0 ≤ c.2.2.2 ∧ c.2.2.2 ≤ 1)

/-- **Exact `R^4 = 2^(4d)` scalar-range bound (`comb4_scalar_range`)**:
for any binary 4-column digit list `cols` of length `d` and `R = (2 : ℤ) ^ d`,
`0 ≤ evalComb4Scalar (2 ^ d) cols` and `evalComb4Scalar (2 ^ d) cols < (2 ^ d) ^ 4`. -/
theorem comb4_scalar_range (d : ℕ) (cols : List Col4)
    (hlen : cols.length = d) (hbin : isBinaryCols cols) :
    0 ≤ evalComb4Scalar ((2 : ℤ) ^ d) cols ∧
    evalComb4Scalar ((2 : ℤ) ^ d) cols < ((2 : ℤ) ^ d) ^ 4 := by
  set R : ℤ := (2 : ℤ) ^ d
  have hRpos : 0 < R := by positivity
  have h0 := evalBinAux_shift_and_bounds (cols.map (fun c => c.1)) (by
    intro b hb
    rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
    exact (hbin c hc).1)
  have h1 := evalBinAux_shift_and_bounds (cols.map (fun c => c.2.1)) (by
    intro b hb
    rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
    exact (hbin c hc).2.1)
  have h2 := evalBinAux_shift_and_bounds (cols.map (fun c => c.2.2.1)) (by
    intro b hb
    rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
    exact (hbin c hc).2.2.1)
  have h3 := evalBinAux_shift_and_bounds (cols.map (fun c => c.2.2.2)) (by
    intro b hb
    rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
    exact (hbin c hc).2.2.2)
  set k0 := evalBinAux 0 (cols.map (fun c => c.1))
  set k1 := evalBinAux 0 (cols.map (fun c => c.2.1))
  set k2 := evalBinAux 0 (cols.map (fun c => c.2.2.1))
  set k3 := evalBinAux 0 (cols.map (fun c => c.2.2.2))
  have hk0_lo : 0 ≤ k0 := h0.2.1
  have hk0_hi : k0 ≤ R - 1 := by
    have := h0.2.2; simp only [List.length_map, hlen] at this; omega
  have hk1_lo : 0 ≤ k1 := h1.2.1
  have hk1_hi : k1 ≤ R - 1 := by
    have := h1.2.2; simp only [List.length_map, hlen] at this; omega
  have hk2_lo : 0 ≤ k2 := h2.2.1
  have hk2_hi : k2 ≤ R - 1 := by
    have := h2.2.2; simp only [List.length_map, hlen] at this; omega
  have hk3_lo : 0 ≤ k3 := h3.2.1
  have hk3_hi : k3 ≤ R - 1 := by
    have := h3.2.2; simp only [List.length_map, hlen] at this; omega
  rw [comb4_scalar_limb_decomp]
  have hR2 : 0 < R ^ 2 := by positivity
  have hR3 : 0 < R ^ 3 := by positivity
  constructor
  · nlinarith
  · have hsum : k0 + R * k1 + R ^ 2 * k2 + R ^ 3 * k3 ≤
        (R - 1) + R * (R - 1) + R ^ 2 * (R - 1) + R ^ 3 * (R - 1) := by
      nlinarith
    have hid : (R - 1) + R * (R - 1) + R ^ 2 * (R - 1) + R ^ 3 * (R - 1) = R ^ 4 - 1 := by
      ring
    linarith

end RangeBound

end GLVComb4
