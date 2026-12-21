import Mathlib

/-!
# SHA-256 (FIPS 180-4) Boolean Identities & Round Invertibility +
# UMAC / NH (CRYPTO 1999) Universal Hash Differential & `1/|F|`-Universality in Lean 4 + Mathlib

Self-contained machine-checked formalization of two standardized symmetric/MAC primitives:

1. **SHA-256 (FIPS 180-4) Boolean Functions & Davies-Meyer Compression Round Bijection**:
   - **Choice (`Ch`) Conditional & 3-Op Optimization Identity (`sha256_ch_identities`)**:
     `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)` selects `y` when `x = true`, selects `z` when `x = false`,
     and equals the 3-operation hardware optimization `z ⊕ (x ∧ (y ⊕ z))`!
   - **Majority (`Maj`) Symmetry, Consensus, & 3-Gate Identity (`sha256_maj_identities`)**:
     `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)` is fully symmetric, satisfies `Maj(x, x, z) = x`,
     and equals `(x ∧ y) ∨ (z ∧ (x ∨ y))`!
   - **SHA-256 Compression Round Exact Invertibility (`sha256_round_bijection`)**:
     over ANY commutative ring `R` (modeling `ZMod (2^32)`) and ANY round functions `S1, Ch, S0, Maj`
     with round constant+message word `kw : R`, the 8-word SHA-256 step function is an EXACT
     two-sided bijection with explicit closed-form inverse (`sha256RoundInv (sha256Round st) = st`
     and `sha256Round (sha256RoundInv st) = st`)!

2. **UMAC / NH (Black-Halevi-Krawczyk-Krovetz-Rogaway, CRYPTO 1999) Universal Hash Family**:
   - **NH Pairwise Differential Identity (`nh_pair_differential`)**:
     over ANY `[CommRing R]`, `nhPair m0 m1 k0 k1 - nhPair m0' m1' k0 k1 =
     (m0 - m0') * k1 + (m1 - m1') * k0 + (m0 * m1 - m0' * m1')`.
   - **NH Prime-Field Exact `1/|F|`-Universality (`nh_unique_collision_key`)**:
     over ANY `[Field F]`, for any distinct message pairs with `m0 ≠ m0'` and any fixed `k0 : F`,
     there is a UNIQUE key `k1 : F` causing `nhPair m0 m1 k0 k1 = nhPair m0' m1' k0 k1`!
   - **Multi-Block NH Single-Pair Differential Isolation (`nh_block_single_diff`)**:
     changing ONLY pair `j` in an `n`-pair NH hash produces a difference equal solely to the
     `j`-th pair differential `nhPair (m0 j) (m1 j) (k0 j) (k1 j) - nhPair (m0' j) (m1' j) (k0 j) (k1 j)`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace SHA256UMAC

/-! ### Section 1: SHA-256 (FIPS 180-4) Boolean Functions & Round Bijection -/

/-- SHA-256 `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)` on Booleans. -/
def sha256Ch (x y z : Bool) : Bool :=
  xor (x && y) ((!x) && z)

/-- SHA-256 `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)` on Booleans. -/
def sha256Maj (x y z : Bool) : Bool :=
  xor (xor (x && y) (x && z)) (y && z)

/-- **SHA-256 `Ch` Conditional Selection & 3-Op Optimization Identity**:
    `Ch(true, y, z) = y`, `Ch(false, y, z) = z`, and `Ch(x, y, z) = z ⊕ (x ∧ (y ⊕ z))`. -/
theorem sha256_ch_identities (x y z : Bool) :
    sha256Ch true y z = y ∧
    sha256Ch false y z = z ∧
    sha256Ch x y z = xor z (x && xor y z) := by
  cases x <;> cases y <;> cases z <;> exact ⟨rfl, rfl, rfl⟩

/-- **SHA-256 `Maj` Symmetry, Consensus, & Disjunctive Hardware Identity**:
    `Maj` is invariant under swaps, satisfies `Maj(x, x, z) = x`, and equals
    `(x ∧ y) ∨ (z ∧ (x ∨ y))`. -/
theorem sha256_maj_identities (x y z : Bool) :
    sha256Maj x y z = sha256Maj y x z ∧
    sha256Maj x y z = sha256Maj x z y ∧
    sha256Maj x x z = x ∧
    sha256Maj x y z = ((x && y) || (z && (x || y))) := by
  cases x <;> cases y <;> cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 8-word SHA-256 compression working state `(a, b, c, d, e, f, g, h)` over a commutative ring `R`. -/
structure SHA256State (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R

/-- One SHA-256 compression round over any commutative ring `R` (e.g. `ZMod (2^32)`). -/
def sha256Round {R : Type*} [CommRing R]
    (S1 S0 : R → R) (Ch Maj : R → R → R → R) (kw : R)
    (st : SHA256State R) : SHA256State R :=
  let t1 := st.h + S1 st.e + Ch st.e st.f st.g + kw
  let t2 := S0 st.a + Maj st.a st.b st.c
  { a := t1 + t2
    b := st.a
    c := st.b
    d := st.c
    e := st.d + t1
    f := st.e
    g := st.f
    h := st.g }

/-- Closed-form inverse of one SHA-256 compression round. -/
def sha256RoundInv {R : Type*} [CommRing R]
    (S1 S0 : R → R) (Ch Maj : R → R → R → R) (kw : R)
    (st' : SHA256State R) : SHA256State R :=
  let t2 := S0 st'.b + Maj st'.b st'.c st'.d
  let t1 := st'.a - t2
  { a := st'.b
    b := st'.c
    c := st'.d
    d := st'.e - t1
    e := st'.f
    f := st'.g
    g := st'.h
    h := t1 - S1 st'.f - Ch st'.f st'.g st'.h - kw }

/-- **SHA-256 Compression Round Exact Two-Sided Bijection**:
    for ANY commutative ring `R`, ANY round functions `S1, S0, Ch, Maj`, and ANY round key+word `kw`,
    `sha256RoundInv` is a left AND right inverse of `sha256Round`! -/
theorem sha256_round_bijection {R : Type*} [CommRing R]
    (S1 S0 : R → R) (Ch Maj : R → R → R → R) (kw : R)
    (st : SHA256State R) :
    sha256RoundInv S1 S0 Ch Maj kw (sha256Round S1 S0 Ch Maj kw st) = st ∧
    sha256Round S1 S0 Ch Maj kw (sha256RoundInv S1 S0 Ch Maj kw st) = st := by
  cases st with
  | mk a b c d e f g h =>
    constructor <;> (unfold sha256Round sha256RoundInv; dsimp only; congr 1 <;> ring)

/-! ### Section 2: UMAC / NH (CRYPTO 1999) Universal Hash Family -/

/-- Single NH message-pair compression step `(m0 + k0) * (m1 + k1)`. -/
def nhPair {R : Type*} [CommRing R] (m0 m1 k0 k1 : R) : R :=
  (m0 + k0) * (m1 + k1)

/-- **NH Pairwise Differential Identity**:
    over ANY commutative ring `R`, the output difference for two message pairs `(m0, m1)` and
    `(m0', m1')` is linear in each key component:
    `nhPair m0 m1 k0 k1 - nhPair m0' m1' k0 k1 = (m0 - m0') * k1 + (m1 - m1') * k0 + (m0 * m1 - m0' * m1')`. -/
theorem nh_pair_differential {R : Type*} [CommRing R] (m0 m1 m0' m1' k0 k1 : R) :
    nhPair m0 m1 k0 k1 - nhPair m0' m1' k0 k1 =
      (m0 - m0') * k1 + (m1 - m1') * k0 + (m0 * m1 - m0' * m1') := by
  unfold nhPair
  ring

/-- **NH Prime-Field Exact `1/|F|`-Universality (Unique Collision Key)**:
    over ANY field `F` (modeling prime-modulus NH), if `m0 ≠ m0'`, then for EVERY fixed `k0 : F`
    there exists a UNIQUE `k1 : F` solving `nhPair m0 m1 k0 k1 = nhPair m0' m1' k0 k1`! -/
theorem nh_unique_collision_key {F : Type*} [Field F]
    (m0 m1 m0' m1' k0 : F) (hne : m0 ≠ m0') :
    ∃! k1 : F, nhPair m0 m1 k0 k1 = nhPair m0' m1' k0 k1 := by
  have hdiff : m0 - m0' ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨-((m1 - m1') * k0 + (m0 * m1 - m0' * m1')) / (m0 - m0'), ?_, ?_⟩
  · have h := nh_pair_differential m0 m1 m0' m1' k0
      (-((m1 - m1') * k0 + (m0 * m1 - m0' * m1')) / (m0 - m0'))
    apply sub_eq_zero.mp
    rw [h]
    field_simp [hdiff]
    ring
  · intro k1 hcol
    have h0 : nhPair m0 m1 k0 k1 - nhPair m0' m1' k0 k1 = 0 := sub_eq_zero.mpr hcol
    rw [nh_pair_differential] at h0
    field_simp [hdiff]
    linear_combination h0

/-- Multi-block NH hash summing `n` pair products `∑ i : Fin n, nhPair (m0 i) (m1 i) (k0 i) (k1 i)`. -/
def nhBlock {R : Type*} [CommRing R] {n : ℕ} (m0 m1 k0 k1 : Fin n → R) : R :=
  ∑ i : Fin n, nhPair (m0 i) (m1 i) (k0 i) (k1 i)

/-- **Multi-Block NH Single-Pair Differential Isolation**:
    if two `n`-pair messages agree on every block `i ≠ j`, then their NH hash difference equals
    EXACTLY the `j`-th pair differential `nhPair (m0 j) (m1 j) (k0 j) (k1 j) - nhPair (m0' j) (m1' j) (k0 j) (k1 j)`! -/
theorem nh_block_single_diff {R : Type*} [CommRing R] {n : ℕ}
    (m0 m1 m0' m1' k0 k1 : Fin n → R) (j : Fin n)
    (hagree : ∀ i : Fin n, i ≠ j → m0 i = m0' i ∧ m1 i = m1' i) :
    nhBlock m0 m1 k0 k1 - nhBlock m0' m1' k0 k1 =
      nhPair (m0 j) (m1 j) (k0 j) (k1 j) - nhPair (m0' j) (m1' j) (k0 j) (k1 j) := by
  unfold nhBlock
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun hnot => absurd (Finset.mem_univ j) hnot)
  rcases hagree i hij with ⟨h0, h1⟩
  rw [h0, h1, sub_self]

end SHA256UMAC
