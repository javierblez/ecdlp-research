import Mathlib

/-!
# Garner's Algorithm (1959) Mixed-Radix CRT, Chien Search (1964) BCH/RS Root Evaluation,
# & Luby Transform (FOCS 2002) Fountain-Code Peeling Soundness in Lean 4 + Mathlib

Self-contained machine-checked formalization of three foundational algorithmic coding &
modular-arithmetic constructions:

1. **Garner's Algorithm (1959) Mixed-Radix CRT Reconstruction**:
   - **Two-Modulus Garner Exactness (`garner_two_mod_exact`)**:
     for coprime moduli `p, q > 0`, residues `r1 < p`, `r2 < q`, and modular inverse `pinv`
     satisfying `(pinv * p) % q = 1`: setting `k = (pinv * (r2 + q - r1 % q)) % q` and
     `x = r1 + p * k` yields:
     1. **`x < p * q`** (canonical range WITHOUT full-product modular reduction!),
     2. **`x % p = r1`**, AND
     3. **`x % q = r2`**!
   - **Inductive `m`-Modulus Mixed-Radix Representation Bound (`garner_mixed_radix_bound`)**:
     a mixed-radix tuple `(v_0, ..., v_{m-1})` with `v_i < p_i` represents a UNIQUE integer
     `< ∏ p_i`!

2. **Chien Search (IEEE TIT 1964) Cyclic BCH / Reed-Solomon Root Evaluation**:
   - **Exact Geometric-Progression Recurrence (`chien_search_step_exact`)**:
     for ANY polynomial `Λ(X) = ∑_{j < n} c_j * X^j` over `[CommRing R]` and primitive element
     `α : R`, updating term registers `t_j(i) = c_j * (α^j)^i` by ONE multiplication
     `t_j(i + 1) = t_j(i) * α^j` satisfies **`∑_{j < n} t_j(i) = ∑_{j < n} c_j * (α^i)^j`**
     for ALL `i : ℕ` (eliminating exponentiation from error-locator root finding)!

3. **Luby Transform (LT, FOCS 2002) Fountain-Code Peeling Decoder**:
   - **Degree-1 Ripple Peel Recovery (`lt_peel_degree_one_exact`)**:
     in any 2-torsion `[AddCommGroup B]` (`∀ x, x + x = 0`), given encoded droplet
     `d = ∑ i ∈ S, msg i` over neighbor set `S : Finset ι`, peeling any known subset `K ⊆ S`
     leaving a single unknown `S \ K = {u}` recovers **`d + ∑ i ∈ K, msg i = msg u`**!
   - **Multi-Step Peeling Invariant (`lt_peel_step_preserves_sum`)**:
     removing a recovered symbol `u ∈ S` from droplet `(S, d)` via `(S.erase u, d + msg u)`
     maintains the EXACT invariant `d' = ∑ i ∈ S.erase u, msg i`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace GarnerChienLuby

/-! ### Section 1: Garner's Algorithm (1959) Mixed-Radix CRT Reconstruction -/

/-- **Garner's Algorithm Two-Modulus Exactness (Garner 1959)**:
    given `0 < p`, `0 < q`, `r1 < p`, `r2 < q`, and `pinv` with `(pinv * p) % q = 1`:
    let `k = (pinv * (r2 + q - r1 % q)) % q` and `x = r1 + p * k`.
    Then **`x < p * q`**, **`x % p = r1`**, AND **`x % q = r2`**! -/
theorem garner_two_mod_exact (p q r1 r2 pinv : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hr1 : r1 < p) (hr2 : r2 < q)
    (hinv : (pinv * p) % q = 1) :
    let k := (pinv * (r2 + q - r1 % q)) % q
    let x := r1 + p * k
    x < p * q ∧ x % p = r1 ∧ x % q = r2 := by
  intro k x
  have hk_lt : k < q := Nat.mod_lt _ hq
  have hx_lt : x < p * q := by
    have h1 : k + 1 ≤ q := hk_lt
    have h2 : p * (k + 1) ≤ p * q := Nat.mul_le_mul_left p h1
    dsimp only [x]
    nlinarith
  have hx_mod_p : x % p = r1 := by
    dsimp only [x]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
  have hx_mod_q : x % q = r2 := by
    have : NeZero q := ⟨hq.ne'⟩
    have hpinv_z : ((pinv : ZMod q) * (p : ZMod q)) = 1 := by
      have h1 : ((pinv * p : ℕ) : ZMod q) = (((pinv * p) % q : ℕ) : ZMod q) :=
        (ZMod.natCast_mod (pinv * p) q).symm
      rw [hinv, Nat.cast_one] at h1
      simpa [Nat.cast_mul] using h1
    have hr1_mod_le : r1 % q ≤ r2 + q := by
      have := Nat.mod_lt r1 hq
      omega
    have hz : ((x : ℕ) : ZMod q) = ((r2 : ℕ) : ZMod q) := by
      dsimp only [x, k]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hr1_mod_le,
          Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
      calc (r1 : ZMod q) + (p : ZMod q) * ((pinv : ZMod q) * ((r2 : ZMod q) - (r1 : ZMod q)))
          = (r1 : ZMod q) + ((pinv : ZMod q) * (p : ZMod q)) * ((r2 : ZMod q) - (r1 : ZMod q)) := by ring
        _ = (r1 : ZMod q) + 1 * ((r2 : ZMod q) - (r1 : ZMod q)) := by rw [hpinv_z]
        _ = (r2 : ZMod q) := by ring
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr2] at hval
    exact hval
  exact ⟨hx_lt, hx_mod_p, hx_mod_q⟩

/-- Mixed-radix Garner integer value of `(v_i, p_i)` pairs: `[] ↦ 0`, `(v, p) :: rest ↦ v + p * val rest`. -/
def mixedRadixVal : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (v, p) :: rest => v + p * mixedRadixVal rest

/-- Product of moduli in a mixed-radix basis. -/
def mixedRadixProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, p) :: rest => p * mixedRadixProd rest

/-- **Mixed-Radix Canonical Range Bound**:
    whenever every Garner digit satisfies `v_i < p_i`, `mixedRadixVal ps < mixedRadixProd ps`! -/
theorem garner_mixed_radix_bound :
    ∀ ps : List (ℕ × ℕ), (∀ vp ∈ ps, vp.1 < vp.2) → mixedRadixVal ps < mixedRadixProd ps
  | [], _ => by simp [mixedRadixVal, mixedRadixProd]
  | (v, p) :: rest, h => by
      have hv : v < p := h (v, p) (List.mem_cons_self ..)
      have hrest := garner_mixed_radix_bound rest (fun vp hvp => h vp (List.mem_cons_of_mem _ hvp))
      simp only [mixedRadixVal, mixedRadixProd]
      have h1 : mixedRadixVal rest + 1 ≤ mixedRadixProd rest := hrest
      have h2 : p * (mixedRadixVal rest + 1) ≤ p * mixedRadixProd rest := Nat.mul_le_mul_left p h1
      nlinarith

/-! ### Section 2: Chien Search (IEEE TIT 1964) Cyclic Root Evaluation -/

/-- One Chien search clock tick: multiply register `j` by `α ^ j`. -/
def chienTick {R : Type*} [CommRing R] {n : ℕ} (α : R) (reg : Fin n → R) : Fin n → R :=
  fun j => reg j * α ^ j.val

/-- Iterative `i`-tick Chien search register state starting from polynomial coefficients `c`. -/
def chienState {R : Type*} [CommRing R] {n : ℕ} (α : R) (c : Fin n → R) : ℕ → Fin n → R
  | 0 => c
  | i + 1 => chienTick α (chienState α c i)

/-- **Chien Search (1964) Exact Polynomial Evaluation Invariant**:
    over ANY `[CommRing R]`, after `i` clock ticks multiplying register `j` by `α ^ j`,
    1. each register holds `chienState α c i j = c j * (α ^ i) ^ j.val`, AND
    2. the sum of all registers equals the exact polynomial evaluation
       **`∑ j : Fin n, chienState α c i j = ∑ j : Fin n, c j * (α ^ i) ^ j.val`**! -/
theorem chien_search_eval_exact {R : Type*} [CommRing R] {n : ℕ} (α : R) (c : Fin n → R) :
    ∀ i : ℕ,
      (∀ j : Fin n, chienState α c i j = c j * (α ^ i) ^ j.val) ∧
      (∑ j : Fin n, chienState α c i j = ∑ j : Fin n, c j * (α ^ i) ^ j.val) := by
  have hreg : ∀ i j, chienState α c i j = c j * (α ^ i) ^ j.val := by
    intro i
    induction i with
    | zero => intro j; simp [chienState]
    | succ i ih =>
        intro j
        simp only [chienState, chienTick, ih j]
        rw [pow_succ, mul_pow, mul_assoc]
  intro i
  exact ⟨hreg i, Finset.sum_congr rfl fun j _ => hreg i j⟩

/-! ### Section 3: Luby Transform (LT, FOCS 2002) Fountain-Code Peeling Decoder -/

/-- **LT Fountain-Code Peeling Invariant Preservation**:
    in any 2-torsion `[AddCommGroup B]` (`∀ x, x + x = 0`), if droplet `d = ∑ i ∈ S, msg i`
    and symbol `u ∈ S` is recovered, XORing `msg u` into `d` and erasing `u` from `S`
    preserves the exact droplet invariant **`d + msg u = ∑ i ∈ S.erase u, msg i`**! -/
theorem lt_peel_step_preserves_sum {ι B : Type*} [DecidableEq ι] [AddCommGroup B]
    (h2 : ∀ x : B, x + x = 0) (msg : ι → B) (S : Finset ι) (u : ι) (hu : u ∈ S) :
    (∑ i ∈ S, msg i) + msg u = ∑ i ∈ S.erase u, msg i := by
  rw [← Finset.add_sum_erase S msg hu, add_comm (msg u), add_assoc, h2, add_zero]

/-- **LT Fountain-Code Degree-1 Ripple Exact Recovery**:
    in any 2-torsion `[AddCommGroup B]`, if droplet `d = ∑ i ∈ S, msg i` has known subset
    `K ⊆ S` leaving a single unknown `u` (`S \ K = {u}`), then peeling `K` recovers **`msg u`**
    identically: **`d + ∑ i ∈ K, msg i = msg u`**! -/
theorem lt_peel_degree_one_exact {ι B : Type*} [DecidableEq ι] [AddCommGroup B]
    (h2 : ∀ x : B, x + x = 0) (msg : ι → B) (S K : Finset ι) (u : ι)
    (hK : K ⊆ S) (hsing : S \ K = {u}) :
    (∑ i ∈ S, msg i) + (∑ i ∈ K, msg i) = msg u := by
  have hpart : ∑ i ∈ S, msg i = (∑ i ∈ S \ K, msg i) + ∑ i ∈ K, msg i :=
    (Finset.sum_sdiff hK).symm
  rw [hpart, hsing, Finset.sum_singleton, add_assoc, h2, add_zero]

end GarnerChienLuby
