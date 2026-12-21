import Mathlib

/-!
# RSA-OAEP (Bellare-Rogaway 1994, RFC 8017) & FF1/FF3 (NIST SP 800-38G)
# Format-Preserving Encryption + Black-Rogaway Cycle-Walking in Lean 4 + Mathlib

Self-contained machine-checked formalization of two classical padding & domain-preserving
encryption constructions:

1. **Bellare-Rogaway (1994) RSA-OAEP (RFC 8017)**:
   - Exact 2-round OAEP Feistel transform (`oaepPad`, `oaepUnpad`) over ANY characteristic-2
     message-block ring `M` and seed ring `R` with ARBITRARY (possibly non-invertible) MGF/hash
     functions `G : R → M` and `H : M → R`.
   - **Exact OAEP Two-Sided Bijection (`oaep_exact_bijection`)**:
     `oaepUnpad G H (oaepPad G H (m, r)) = (m, r)` and `oaepPad G H (oaepUnpad G H (X, Y)) = (X, Y)`.
   - **End-to-End RSA-OAEP Trapdoor Decryption Exactness (`rsa_oaep_end_to_end_exact`)**:
     composing OAEP with ANY trapdoor permutation `(f, f_inv)` (such as RSA `x ↦ x^e mod N`
     with inverse `y ↦ y^d mod N`) recovers `(m, r)` identically.

2. **FF1 / FF3 (NIST SP 800-38G) Format-Preserving Encryption & Black-Rogaway Cycle-Walking**:
   - **Unbalanced Modular Feistel (`fpe_alternating_round_bijective`)**: over ANY two arbitrary
     additive groups `A, B` (in particular arbitrary decimal radices `ZMod (10^u) × ZMod (10^v)`!),
     alternating modular addition Feistel rounds are exact two-sided bijections for ANY arbitrary
     PRFs `F : B → A`, `G : A → B`.
   - **Multi-Round Alternating FF1/FF3 Network Bijection (`fpe_ff1_nround_bijective`)**:
     for ANY list of round-function pairs `rs : List ((B → A) × (A → B))`.
   - **Black-Rogaway (2002) Cycle-Walking Exact First-Return Inversion Theorem
     (`cycle_walking_exact_inverse`)**: for ANY permutation `(E, D)` on `X` and ANY target
     subdomain `S : Set X`, if `k` is the exact first return time of `E` from `x ∈ S` into `S`
     (`E^[k] x ∈ S` and `∀ j, 0 < j → j < k → E^[j] x ∉ S`), then `k` is ALSO the exact first
     return time of `D` from `y = E^[k] x` back into `S`, and **`D^[k] y = x`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace OAEPFPE

/-! ### Section 1: Bellare-Rogaway (1994) RSA-OAEP (RFC 8017) -/

/-- OAEP 2-round Feistel padding `(m, r) ↦ (m + G r, r + H (m + G r))`. -/
def oaepPad {M R : Type*} [Add M] [Add R] (G : R → M) (H : M → R) (p : M × R) : M × R :=
  let X := p.1 + G p.2
  let Y := p.2 + H X
  (X, Y)

/-- OAEP exact unpadding `(X, Y) ↦ (X + G (Y + H X), Y + H X)`. -/
def oaepUnpad {M R : Type*} [Add M] [Add R] (G : R → M) (H : M → R) (c : M × R) : M × R :=
  let r := c.2 + H c.1
  let m := c.1 + G r
  (m, r)

/-- **Bellare-Rogaway (1994) OAEP Exact Two-Sided Bijection**:
    over ANY characteristic-2 message ring `M` and seed ring `R` and ANY arbitrary hash/MGF
    functions `G : R → M` and `H : M → R`, `oaepPad G H` and `oaepUnpad G H` are exact
    two-sided inverses! -/
theorem oaep_exact_bijection {M R : Type*} [CommRing M] [CommRing R]
    (hM2 : ∀ x : M, x + x = 0) (hR2 : ∀ y : R, y + y = 0)
    (G : R → M) (H : M → R) (p c : M × R) :
    oaepUnpad G H (oaepPad G H p) = p ∧
    oaepPad G H (oaepUnpad G H c) = c := by
  have hcancelM : ∀ a b : M, a + b + b = a := fun a b => by
    calc a + b + b = a + (b + b) := by ring
      _ = a := by rw [hM2 b, add_zero]
  have hcancelR : ∀ a b : R, a + b + b = a := fun a b => by
    calc a + b + b = a + (b + b) := by ring
      _ = a := by rw [hR2 b, add_zero]
  constructor
  · rcases p with ⟨m, r⟩
    dsimp only [oaepPad, oaepUnpad]
    rw [hcancelR r (H (m + G r)), hcancelM m (G r)]
  · rcases c with ⟨X, Y⟩
    dsimp only [oaepPad, oaepUnpad]
    rw [hcancelM X (G (Y + H X)), hcancelR Y (H X)]

/-- **End-to-End RSA-OAEP Trapdoor Decryption Exactness**:
    wrapping `oaepPad` inside ANY trapdoor permutation `(f, f_inv)` with `∀ z, f_inv (f z) = z`
    (modeling RSA encryption `z ↦ z^e mod N` and decryption `w ↦ w^d mod N`) recovers the exact
    plaintext-and-seed pair `(m, r)`! -/
theorem rsa_oaep_end_to_end_exact {M R : Type*} [CommRing M] [CommRing R]
    (hM2 : ∀ x : M, x + x = 0) (hR2 : ∀ y : R, y + y = 0)
    (G : R → M) (H : M → R)
    (f f_inv : M × R → M × R) (hRSA : ∀ z, f_inv (f z) = z)
    (m : M) (r : R) :
    oaepUnpad G H (f_inv (f (oaepPad G H (m, r)))) = (m, r) := by
  rw [hRSA]
  exact (oaep_exact_bijection hM2 hR2 G H (m, r) (m, r)).1

/-! ### Section 2: FF1 / FF3 (NIST SP 800-38G) Unbalanced Modular Feistel & Cycle-Walking -/

/-- One alternating 2-step FF1/FF3 unbalanced modular Feistel double-round on arbitrary additive
    groups `A × B` (e.g. `ZMod (10^u) × ZMod (10^v)`):
    first `L' = L + F R`, then `R' = R + G L'`. -/
def ff1DoubleRound {A B : Type*} [AddGroup A] [AddGroup B]
    (F : B → A) (G : A → B) (p : A × B) : A × B :=
  let L' := p.1 + F p.2
  let R' := p.2 + G L'
  (L', R')

/-- Exact inverse of one alternating FF1/FF3 double-round:
    first `R = R' - G L'`, then `L = L' - F R`. -/
def ff1DoubleRoundInv {A B : Type*} [AddGroup A] [AddGroup B]
    (F : B → A) (G : A → B) (p : A × B) : A × B :=
  let R := p.2 - G p.1
  let L := p.1 - F R
  (L, R)

/-- **FF1/FF3 Alternating Unbalanced Modular Feistel Exact Bijectivity**:
    for ANY two additive groups `A, B` (arbitrary decimal/alphanumeric radices!) and ANY arbitrary
    round functions `F : B → A`, `G : A → B`, `ff1DoubleRound F G` is an exact two-sided bijection! -/
theorem fpe_alternating_round_bijective {A B : Type*} [AddGroup A] [AddGroup B]
    (F : B → A) (G : A → B) (p q : A × B) :
    ff1DoubleRoundInv F G (ff1DoubleRound F G p) = p ∧
    ff1DoubleRound F G (ff1DoubleRoundInv F G q) = q := by
  constructor
  · rcases p with ⟨L, R⟩
    dsimp only [ff1DoubleRound, ff1DoubleRoundInv]
    rw [add_sub_cancel_right, add_sub_cancel_right]
  · rcases q with ⟨L', R'⟩
    dsimp only [ff1DoubleRound, ff1DoubleRoundInv]
    rw [sub_add_cancel, sub_add_cancel]

/-- Multi-round FF1/FF3 unbalanced modular Feistel network over a list of round pairs. -/
def ff1Network {A B : Type*} [AddGroup A] [AddGroup B] :
    List ((B → A) × (A → B)) → A × B → A × B
  | [], p => p
  | (F, G) :: rest, p => ff1Network rest (ff1DoubleRound F G p)

/-- Exact inverse of multi-round FF1/FF3 network. -/
def ff1NetworkInv {A B : Type*} [AddGroup A] [AddGroup B] :
    List ((B → A) × (A → B)) → A × B → A × B
  | [], p => p
  | (F, G) :: rest, p => ff1DoubleRoundInv F G (ff1NetworkInv rest p)

/-- **Multi-Round FF1/FF3 Unbalanced Modular Feistel Exact Bijection**:
    for ANY list of round-function pairs `rs` on ANY `A × B`, `ff1Network rs` and
    `ff1NetworkInv rs` are exact two-sided inverses! -/
theorem fpe_ff1_nround_bijective {A B : Type*} [AddGroup A] [AddGroup B]
    (rs : List ((B → A) × (A → B))) :
    (∀ p, ff1NetworkInv rs (ff1Network rs p) = p) ∧
    (∀ q, ff1Network rs (ff1NetworkInv rs q) = q) := by
  induction rs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons fg rest ih =>
    rcases fg with ⟨F, G⟩
    constructor
    · intro p
      simp only [ff1Network, ff1NetworkInv, ih.1]
      exact (fpe_alternating_round_bijective F G p p).1
    · intro q
      simp only [ff1Network, ff1NetworkInv]
      rw [(fpe_alternating_round_bijective F G (ff1NetworkInv rest q) (ff1NetworkInv rest q)).2, ih.2]

private lemma iterate_inv_cancel {X : Type*} (E D : X → X) (hDE : ∀ x, D (E x) = x) :
    ∀ (k : ℕ) (x : X), D^[k] (E^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hDE]
    exact iterate_inv_cancel E D hDE k x

private lemma iterate_inv_sub {X : Type*} (E D : X → X) (hDE : ∀ x, D (E x) = x)
    (k j : ℕ) (hjk : j ≤ k) (x : X) :
    D^[j] (E^[k] x) = E^[k - j] x := by
  have hsplit : k = j + (k - j) := (Nat.add_sub_of_le hjk).symm
  conv_lhs => rw [hsplit, Function.iterate_add_apply]
  exact iterate_inv_cancel E D hDE j (E^[k - j] x)

/-- **Black-Rogaway (2002) Cycle-Walking Exact First-Return Inversion Theorem**:
    for ANY permutation `(E, D)` on `X` (`∀ x, D (E x) = x`), ANY subdomain `S : Set X`,
    and ANY `x ∈ S` whose first positive return under `E` into `S` occurs at step `k ≥ 1`
    (`E^[k] x ∈ S` and `∀ j, 0 < j → j < k → E^[j] x ∉ S`):
    let `y = E^[k] x`. Then iterating `D` from `y`:
    1. stays OUTSIDE `S` at every intermediate step `0 < j < k` (`D^[j] y ∉ S`),
    2. lands back in `S` at step `k` (`D^[k] y ∈ S`), and
    3. recovers **`D^[k] y = x`** EXACTLY! -/
theorem cycle_walking_exact_inverse {X : Type*} (E D : X → X)
    (hDE : ∀ x, D (E x) = x) (S : Set X) (x : X) (hx : x ∈ S)
    (k : ℕ) (hfirst : ∀ j : ℕ, 0 < j → j < k → E^[j] x ∉ S) :
    let y : X := E^[k] x
    (∀ j : ℕ, 0 < j → j < k → D^[j] y ∉ S) ∧ D^[k] y ∈ S ∧ D^[k] y = x := by
  intro y
  have hrec : D^[k] y = x := iterate_inv_cancel E D hDE k x
  refine ⟨?_, hrec ▸ hx, hrec⟩
  intro j hj0 hjk
  dsimp only [y]
  rw [iterate_inv_sub E D hDE k j (le_of_lt hjk) x]
  exact hfirst (k - j) (by omega) (by omega)

end OAEPFPE
