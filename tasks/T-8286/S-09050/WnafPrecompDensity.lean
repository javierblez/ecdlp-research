import Mathlib.Tactic

/-!
# T-8286 companion: w-NAF odd-multiple precomputation chain and non-adjacency density bound

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R363`.

Proves `ECDLP.R363.H2`:
1. By induction on `j : ℕ`, the iterative odd-multiple precomputation recurrence
   `oddMult P (2 • P) j = (2 * j + 1) • P` holds in any additive commutative
   group `G` (and likewise `oddMultRing P (2 * P) j = (2 * j + 1) * P` in any
   commutative ring `R`).
2. The block-packing density bound: `(m - 1) * w + 1 ≤ L → w * m ≤ L + w - 1`
   for all `m w L : ℕ` (and also over `ℤ`), together with the list-level packing
   theorem deriving `(m - 1) * w + 1 ≤ L` from any strictly `w`-spaced list of
   `m` nonzero digit positions in `[0, L)`.
-/

namespace ECDLP.R363

/-- Iterative odd-multiple precomputation chain in an additive commutative group:
`oddMult P Q 0 = P`, `oddMult P Q (j + 1) = oddMult P Q j + Q`. -/
def oddMult {G : Type*} [AddCommGroup G] (P Q : G) : ℕ → G
  | 0 => P
  | j + 1 => oddMult P Q j + Q

/-- Ring-scalar variant `oddMultRing P Q j` for direct multiplicative notation
`oddMultRing P (2 * P) j = (2 * j + 1) * P`. -/
def oddMultRing {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => P
  | j + 1 => oddMultRing P Q j + Q

/-- Inductive proof of the odd-multiple precomputation chain in any `AddCommGroup`. -/
theorem oddMult_eq {G : Type*} [AddCommGroup G] (P : G) :
    ∀ j : ℕ, oddMult P (2 • P) j = (2 * j + 1) • P
  | 0 => by simp [oddMult]
  | j + 1 => by
    rw [oddMult, oddMult_eq P j, ← add_nsmul]
    congr 1

/-- Signed negation of a precomputed odd multiple yields `[-(2j + 1)]P` at zero
extra precomputation cost. -/
theorem neg_oddMult_eq {G : Type*} [AddCommGroup G] (P : G) (j : ℕ) :
    -(oddMult P (2 • P) j) = (-(2 * (j : ℤ) + 1)) • P := by
  rw [oddMult_eq P j, neg_zsmul, ← natCast_zsmul]
  push_cast
  rfl

/-- Ring-notation companion: `oddMultRing P (2 * P) j = (2 * j + 1) * P`. -/
theorem oddMultRing_eq {R : Type*} [CommRing R] (P : R) :
    ∀ j : ℕ, oddMultRing P (2 * P) j = (2 * j + 1 : R) * P
  | 0 => by simp [oddMultRing]
  | j + 1 => by
    rw [oddMultRing, oddMultRing_eq P j]
    push_cast
    ring

/-- Block-packing density bound over `ℕ`: `(m - 1) * w + 1 ≤ L → w * m ≤ L + w - 1`. -/
theorem block_packing_bound (m w L : ℕ) (h : (m - 1) * w + 1 ≤ L) :
    w * m ≤ L + w - 1 := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel] at h
    have hmul : w * (k + 1) = k * w + w := by ring
    omega

/-- Block-packing density bound over `ℤ` (without truncated subtraction). -/
theorem block_packing_bound_int (m w L : ℤ) (h : (m - 1) * w + 1 ≤ L) :
    w * m ≤ L + w - 1 := by
  linarith

/-- **T-8286 target theorem `ECDLP.R363.H2`**: combines the inductive odd-multiple
precomputation identity `oddMult P (2 • P) j = (2 * j + 1) • P` for all `j : ℕ`
with the block-packing density bound `(m - 1) * w + 1 ≤ L → w * m ≤ L + w - 1`. -/
theorem H2 {G : Type*} [AddCommGroup G] (P : G) (j m w L : ℕ) :
    oddMult P (2 • P) j = (2 * j + 1) • P ∧
    ((m - 1) * w + 1 ≤ L → w * m ≤ L + w - 1) :=
  ⟨oddMult_eq P j, block_packing_bound m w L⟩

/-- Predicate stating that consecutive indices in a list of nonzero `w`-NAF digit
positions are separated by at least `w` and all lie strictly below `L`. -/
def WSpacedBelow (w L : ℕ) : List ℕ → Prop
  | [] => True
  | [p] => p < L
  | p :: q :: rest => p + w ≤ q ∧ WSpacedBelow w L (q :: rest)

/-- Helper: in a `w`-spaced list starting at `p` below `L`, `p + rest.length * w < L`. -/
theorem wSpacedBelow_span (w L : ℕ) :
    ∀ (p : ℕ) (rest : List ℕ), WSpacedBelow w L (p :: rest) → p + rest.length * w < L
  | p, [], h => by simpa [WSpacedBelow] using h
  | p, q :: rest, ⟨hgap, htail⟩ => by
    have ih := wSpacedBelow_span w L q rest htail
    simp only [List.length_cons]
    have hmul : (rest.length + 1) * w = rest.length * w + w := by ring
    omega

/-- Any nonempty `w`-spaced list of `m` nonzero digit positions in `[0, L)` satisfies
`(m - 1) * w + 1 ≤ L`, and hence `w * m ≤ L + w - 1`. -/
theorem wnaf_nonadj_density_bound (w L : ℕ) (pos : List ℕ)
    (hne : pos ≠ []) (hsp : WSpacedBelow w L pos) :
    (pos.length - 1) * w + 1 ≤ L ∧ w * pos.length ≤ L + w - 1 := by
  cases pos with
  | nil => exact False.elim (hne rfl)
  | cons p rest =>
    have hspan := wSpacedBelow_span w L p rest hsp
    have hpack : ((p :: rest).length - 1) * w + 1 ≤ L := by
      simp only [List.length_cons, Nat.add_sub_cancel]
      omega
    exact ⟨hpack, block_packing_bound (p :: rest).length w L hpack⟩

end ECDLP.R363
