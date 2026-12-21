import Mathlib

/-!
# Bloom Filters (1970), Cuckoo Filters (CoNEXT 2014), & Rabin Rolling Fingerprints (1981)
# in Lean 4 + Mathlib

Self-contained machine-checked formalization of three foundational probabilistic/algebraic
hashing and fingerprinting data structures:

1. **Bloom Filters (Bloom, CACM 1970)**:
   - **Zero False Negatives & Monotonicity (`bloom_zero_false_negatives`)**:
     inserting `x` into any Bloom bitset `B : Finset ι` ensures `bloomQuery h (bloomInsert h B x) x`
     AND preserves acceptance of every previously accepted item `y`.
   - **Batch Union Homomorphism (`bloom_union_homomorphism`)**:
     building a Bloom filter over `S1 ∪ S2` equals the exact bitwise OR (set union) of the
     Bloom filters for `S1` and `S2`!

2. **Cuckoo Filters (Fan-Andersen-Kaminsky-Mitzenmacher, CoNEXT 2014)**:
   - **Partial-Key Alternate-Bucket Exact Involution (`cuckoo_alt_bucket_involution`)**:
     in any 2-torsion `[AddCommGroup G]` (`∀ x, x + x = 0`, modeling `BitVec m` XOR),
     `altBucket H i fp = i + H fp` satisfies `altBucket H (altBucket H i fp) fp = i`!
   - **Cuckoo Eviction Candidate-Set Invariance (`cuckoo_eviction_preserves_pair`)**:
     if an item's current bucket `cur` belongs to its candidate pair `{i1, altBucket H i1 fp}`,
     then kicking it to `altBucket H cur fp` keeps it strictly inside `{i1, altBucket H i1 fp}`!

3. **Rabin Fingerprinting (Rabin, 1981) Rolling Polynomial Hash**:
   - **Block-Concatenation Homomorphism (`rabin_concat_homomorphism`)**:
     over ANY `[CommRing R]`, `rabinEval α (u ++ v) = rabinEval α u * α ^ v.length + rabinEval α v`!
   - **`O(1)` Rolling-Window Slide Equation (`rabin_rolling_window_exact`)**:
     sliding a window from `a :: mid` to `mid ++ [b]` satisfies
     `rabinEval α (mid ++ [b]) = (rabinEval α (a :: mid) - a * α ^ mid.length) * α + b`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace CuckooBloomRabin

/-! ### Section 1: Bloom Filters (1970) -/

/-- Insert element `x` into a Bloom filter `B : Finset ι` using `k` hash functions `h`. -/
def bloomInsert {α ι : Type*} [DecidableEq ι] {k : ℕ}
    (h : Fin k → α → ι) (B : Finset ι) (x : α) : Finset ι :=
  B ∪ Finset.univ.image (fun t => h t x)

/-- Bloom filter membership query: all `k` hashed indices are set in `B`. -/
def bloomQuery {α ι : Type*} {k : ℕ} (h : Fin k → α → ι) (B : Finset ι) (x : α) : Prop :=
  ∀ t : Fin k, h t x ∈ B

/-- Build a Bloom filter from a finite set of elements `S : Finset α`. -/
def bloomFromSet {α ι : Type*} [DecidableEq ι] {k : ℕ}
    (h : Fin k → α → ι) (S : Finset α) : Finset ι :=
  S.biUnion (fun x => Finset.univ.image (fun t => h t x))

/-- **Bloom Filter Zero False Negatives & Insertion Monotonicity**:
    after inserting `x` into `B`, querying `x` ALWAYS succeeds, and any element `y` previously
    accepted by `B` remains accepted! -/
theorem bloom_zero_false_negatives {α ι : Type*} [DecidableEq ι] {k : ℕ}
    (h : Fin k → α → ι) (B : Finset ι) (x : α) :
    bloomQuery h (bloomInsert h B x) x ∧
    ∀ y : α, bloomQuery h B y → bloomQuery h (bloomInsert h B x) y := by
  constructor
  · intro t
    unfold bloomInsert
    exact Finset.mem_union_right B (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  · intro y hy t
    unfold bloomInsert
    exact Finset.mem_union_left _ (hy t)

/-- **Bloom Filter Set-Union Homomorphism**:
    `bloomFromSet h (S1 ∪ S2) = bloomFromSet h S1 ∪ bloomFromSet h S2` and every `x ∈ S1 ∪ S2`
    passes `bloomQuery`. -/
theorem bloom_union_homomorphism {α ι : Type*} [DecidableEq α] [DecidableEq ι] {k : ℕ}
    (h : Fin k → α → ι) (S1 S2 : Finset α) :
    bloomFromSet h (S1 ∪ S2) = bloomFromSet h S1 ∪ bloomFromSet h S2 ∧
    ∀ x ∈ S1 ∪ S2, bloomQuery h (bloomFromSet h (S1 ∪ S2)) x := by
  constructor
  · ext j
    simp only [bloomFromSet, Finset.mem_biUnion, Finset.mem_union]
    exact ⟨fun ⟨x, hx, hj⟩ => hx.elim (fun h1 => Or.inl ⟨x, h1, hj⟩) (fun h2 => Or.inr ⟨x, h2, hj⟩),
           fun h => h.elim (fun ⟨x, h1, hj⟩ => ⟨x, Or.inl h1, hj⟩) (fun ⟨x, h2, hj⟩ => ⟨x, Or.inr h2, hj⟩)⟩
  · intro x hx t
    unfold bloomFromSet
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩

/-! ### Section 2: Cuckoo Filters (CoNEXT 2014) Partial-Key Involution -/

/-- Cuckoo filter partial-key alternate bucket `i' = i + H fp` in a 2-torsion `[AddCommGroup G]`. -/
def cuckooAltBucket {G Fp : Type*} [AddCommGroup G] (H : Fp → G) (i : G) (fp : Fp) : G :=
  i + H fp

/-- **Cuckoo Filter Partial-Key Alternate-Bucket Involution**:
    in any 2-torsion `[AddCommGroup G]` (`∀ x, x + x = 0`),
    `cuckooAltBucket H (cuckooAltBucket H i fp) fp = i`! -/
theorem cuckoo_alt_bucket_involution {G Fp : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (H : Fp → G) (i : G) (fp : Fp) :
    cuckooAltBucket H (cuckooAltBucket H i fp) fp = i := by
  unfold cuckooAltBucket
  rw [add_assoc, h2, add_zero]

/-- **Cuckoo Filter Eviction Candidate-Pair Invariance**:
    if an item with primary bucket `i1` and fingerprint `fp` currently resides at
    `cur = i1 ∨ cur = cuckooAltBucket H i1 fp`, then relocating it to `cuckooAltBucket H cur fp`
    ALWAYS keeps it in `{i1, cuckooAltBucket H i1 fp}` (guaranteeing lookup completeness)! -/
theorem cuckoo_eviction_preserves_pair {G Fp : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (H : Fp → G) (i1 cur : G) (fp : Fp)
    (hcur : cur = i1 ∨ cur = cuckooAltBucket H i1 fp) :
    cuckooAltBucket H cur fp = i1 ∨ cuckooAltBucket H cur fp = cuckooAltBucket H i1 fp := by
  rcases hcur with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (cuckoo_alt_bucket_involution h2 H i1 fp)

/-! ### Section 3: Rabin Fingerprinting (1981) Rolling Polynomial Hash -/

/-- MSB-first Horner polynomial evaluation with accumulator `acc`. -/
def rabinAcc {R : Type*} [CommRing R] (α : R) : R → List R → R
  | acc, [] => acc
  | acc, c :: cs => rabinAcc α (acc * α + c) cs

/-- Rabin polynomial fingerprint of a symbol sequence `s : List R` evaluated at `α : R`. -/
def rabinEval {R : Type*} [CommRing R] (α : R) (s : List R) : R :=
  rabinAcc α 0 s

private lemma rabinAcc_shift {R : Type*} [CommRing R] (α : R) :
    ∀ (v : List R) (acc : R), rabinAcc α acc v = acc * α ^ v.length + rabinAcc α 0 v
  | [], acc => by simp [rabinAcc]
  | c :: cs, acc => by
      simp only [rabinAcc, List.length_cons, zero_mul, zero_add]
      rw [rabinAcc_shift α cs (acc * α + c), rabinAcc_shift α cs c]
      ring

private lemma rabinAcc_append {R : Type*} [CommRing R] (α : R) :
    ∀ (u v : List R) (acc : R), rabinAcc α acc (u ++ v) = rabinAcc α (rabinAcc α acc u) v
  | [], _, _ => rfl
  | c :: us, v, acc => by
      simp only [List.cons_append, rabinAcc]
      exact rabinAcc_append α us v (acc * α + c)

/-- **Rabin Fingerprinting Block-Concatenation Homomorphism**:
    over ANY `[CommRing R]`, for ANY two symbol blocks `u, v : List R`,
    `rabinEval α (u ++ v) = rabinEval α u * α ^ v.length + rabinEval α v`! -/
theorem rabin_concat_homomorphism {R : Type*} [CommRing R] (α : R) (u v : List R) :
    rabinEval α (u ++ v) = rabinEval α u * α ^ v.length + rabinEval α v := by
  unfold rabinEval
  rw [rabinAcc_append, rabinAcc_shift]

/-- **Rabin `O(1)` Rolling-Window Slide Theorem**:
    shifting a window from `a :: mid` to `mid ++ [b]` updates the fingerprint in `O(1)` ring
    operations: `rabinEval α (mid ++ [b]) = (rabinEval α (a :: mid) - a * α ^ mid.length) * α + b`! -/
theorem rabin_rolling_window_exact {R : Type*} [CommRing R] (α a b : R) (mid : List R) :
    rabinEval α (mid ++ [b]) = (rabinEval α (a :: mid) - a * α ^ mid.length) * α + b := by
  have h1 : rabinEval α (mid ++ [b]) = rabinEval α mid * α + b := by
    rw [rabin_concat_homomorphism]
    simp [rabinEval, rabinAcc]
  have h2 : rabinEval α (a :: mid) = a * α ^ mid.length + rabinEval α mid := by
    have hcons : a :: mid = [a] ++ mid := rfl
    rw [hcons, rabin_concat_homomorphism]
    simp [rabinEval, rabinAcc]
  rw [h1, h2]
  ring

end CuckooBloomRabin
