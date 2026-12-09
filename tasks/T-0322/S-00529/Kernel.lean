/-! Finite-word arithmetic kernel of S-00375 (np_mod_mul and np_mont_inv_tree), core Lean 4 only. -/
namespace Kernel

/-- B = 2^19 : `B_SHIFT = 19`, `B_MASK = 2^19 - 1`. `x & B_MASK = x % B`, `x >> 19 = x / B`, `x << 19 = x * B`. -/
def B : Nat := 2 ^ 19

/-- The submitted `np_mod_mul` with Python/NumPy bit operations replaced by Nat operations. -/
def mulKernel (p u v : Nat) : Nat :=
  let u0 := u % B
  let u1 := u / B
  let v0 := v % B
  let v1 := v / B
  let t := (u1 * v1) % p
  let t2 := (t * B + u1 * v0 + u0 * v1) % p
  (t2 * B + u0 * v0) % p

/-- Bounds of all unsigned 64-bit intermediates, for 0 < p < 2^44 and u, v < p. -/
theorem mulKernel_no_overflow (p u v : Nat) (hp : 0 < p) (hp44 : p < 2 ^ 44)
    (hu : u < p) (hv : v < p) :
    (u / B) * (v / B) < 2 ^ 64 ∧
    ((u / B) * (v / B)) % p * B < 2 ^ 64 ∧
    (((u / B) * (v / B)) % p * B + (u / B) * (v % B) + (u % B) * (v / B)) < 2 ^ 64 ∧
    ((((u / B) * (v / B)) % p * B + (u / B) * (v % B) + (u % B) * (v / B)) % p) * B
        + (u % B) * (v % B) < 2 ^ 64 := by
  have hB : B = 2 ^ 19 := rfl
  have hu44 : u < 2 ^ 44 := Nat.lt_trans hu hp44
  have hv44 : v < 2 ^ 44 := Nat.lt_trans hv hp44
  have hu1 : u / B < 2 ^ 25 := by
    rw [hB]; exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [← Nat.pow_add] using hu44)
  have hv1 : v / B < 2 ^ 25 := by
    rw [hB]; exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [← Nat.pow_add] using hv44)
  have hu0 : u % B < 2 ^ 19 := by rw [hB]; exact Nat.mod_lt _ (by decide)
  have hv0 : v % B < 2 ^ 19 := by rw [hB]; exact Nat.mod_lt _ (by decide)
  have h11 : (u / B) * (v / B) < 2 ^ 50 := by
    have := Nat.mul_lt_mul'' hu1 hv1
    simpa [← Nat.pow_add] using this
  have h10 : (u / B) * (v % B) < 2 ^ 44 := by
    have := Nat.mul_lt_mul'' hu1 hv0
    simpa [← Nat.pow_add] using this
  have h01 : (u % B) * (v / B) < 2 ^ 44 := by
    have := Nat.mul_lt_mul'' hu0 hv1
    simpa [← Nat.pow_add] using this
  have h00 : (u % B) * (v % B) < 2 ^ 38 := by
    have := Nat.mul_lt_mul'' hu0 hv0
    simpa [← Nat.pow_add] using this
  have ht : ((u / B) * (v / B)) % p < 2 ^ 44 := Nat.lt_trans (Nat.mod_lt _ hp) hp44
  have htB : ((u / B) * (v / B)) % p * B < 2 ^ 63 := by
    rw [hB]
    calc _ < 2 ^ 44 * 2 ^ 19 := Nat.mul_lt_mul_of_lt_of_le ht (Nat.le_refl _) (by decide)
      _ = 2 ^ 63 := by rw [← Nat.pow_add]
  have hs : (((u / B) * (v / B)) % p * B + (u / B) * (v % B) + (u % B) * (v / B)) < 2 ^ 64 := by
    have : (2:Nat) ^ 63 + 2 ^ 44 + 2 ^ 44 < 2 ^ 64 := by decide
    omega
  have ht2 : ((((u / B) * (v / B)) % p * B + (u / B) * (v % B) + (u % B) * (v / B)) % p) < 2 ^ 44 :=
    Nat.lt_trans (Nat.mod_lt _ hp) hp44
  have ht2B : ((((u / B) * (v / B)) % p * B + (u / B) * (v % B) + (u % B) * (v / B)) % p) * B < 2 ^ 63 := by
    rw [hB]
    calc _ < 2 ^ 44 * 2 ^ 19 := Nat.mul_lt_mul_of_lt_of_le ht2 (Nat.le_refl _) (by decide)
      _ = 2 ^ 63 := by rw [← Nat.pow_add]
  refine ⟨by have : (2:Nat)^50 < 2^64 := by decide
             omega, by have : (2:Nat)^63 < 2^64 := by decide
                       omega, hs, ?_⟩
  have : (2:Nat) ^ 63 + 2 ^ 38 < 2 ^ 64 := by decide
  omega

theorem modLem (p a c d : Nat) : (a % p * c + d) % p = (a * c + d) % p := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- Exact correctness of the split-limb product (no range hypothesis needed beyond p > 0). -/
theorem mulKernel_correct (p u v : Nat) : mulKernel p u v = (u * v) % p := by
  unfold mulKernel
  simp only []
  have hu : u = (u / B) * B + u % B := (Nat.div_add_mod' u B).symm
  have hv : v = (v / B) * B + v % B := (Nat.div_add_mod' v B).symm
  generalize u / B = u1 at *
  generalize u % B = u0 at *
  generalize v / B = v1 at *
  generalize v % B = v0 at *
  subst hu hv
  generalize B = b
  rw [modLem]
  have e1 : ((u1 * v1 % p * b + u1 * v0 + u0 * v1) * b + u0 * v0)
      = (u1 * v1 % p) * (b * b) + ((u1 * v0 + u0 * v1) * b + u0 * v0) := by grind
  rw [e1, modLem]
  congr 1
  grind

/-! Product tree (`np_mont_inv_tree`)

A complete binary tree with `2^k` leaves. Level `j+1` is `np_mod_mul(cur[0::2], cur[1::2])`, i.e. the
node is the product of its left (even index) and right (odd index) child. On the way down,
`out[0::2] = inv_cur * vals[1::2]` and `out[1::2] = inv_cur * vals[0::2]`: the left child receives
`inv(parent) * value(right sibling)` and vice versa. -/

inductive Tree where
  | leaf (x : Nat) : Tree
  | node (l r : Tree) : Tree

namespace Tree

def leaves : Tree → List Nat
  | leaf x => [x]
  | node l r => leaves l ++ leaves r

/-- Number of leaves is a power of two (the only shapes `np_mont_inv_tree` accepts). -/
def size : Tree → Nat
  | leaf _ => 1
  | node l r => size l + size r

/-- All leaves are reduced residues. -/
def Reduced (p : Nat) (t : Tree) : Prop := ∀ x ∈ leaves t, x < p

/-- Upward pass, with the field multiplication `f` (the kernel). -/
def prod (f : Nat → Nat → Nat) : Tree → Nat
  | leaf x => x
  | node l r => f (prod f l) (prod f r)

/-- Downward pass: `down f t inv` lists the values written to the leaf level. -/
def down (f : Nat → Nat → Nat) : Tree → Nat → List Nat
  | leaf _, inv => [inv]
  | node l r, inv => down f l (f inv (prod f r)) ++ down f r (f inv (prod f l))

theorem leaves_length_down (f : Nat → Nat → Nat) (t : Tree) (inv : Nat) :
    (down f t inv).length = (leaves t).length := by
  induction t generalizing inv with
  | leaf x => rfl
  | node l r ihl ihr => simp [down, leaves, ihl, ihr]

/-- Plain product of a list of naturals. -/
def lprod : List Nat → Nat
  | [] => 1
  | x :: xs => x * lprod xs

theorem lprod_append (a b : List Nat) : lprod (a ++ b) = lprod a * lprod b := by
  induction a with
  | nil => simp [lprod]
  | cons x xs ih => simp [lprod, ih, Nat.mul_assoc]

/-- Upward pass computes the product of the leaves modulo p, for any exact multiplier `f`. -/
theorem prod_mod (p : Nat) (f : Nat → Nat → Nat) (hf : ∀ a b, f a b = (a * b) % p) :
    ∀ t : Tree, prod f t % p = lprod (leaves t) % p := by
  intro t
  induction t with
  | leaf x => simp [prod, leaves, lprod]
  | node l r ihl ihr =>
    simp only [prod, leaves, lprod_append, hf]
    rw [Nat.mod_mod, Nat.mul_mod, ihl, ihr, ← Nat.mul_mod]

/-- Every tree value is a reduced residue when all leaves are and `f` reduces mod p. -/
theorem prod_lt (p : Nat) (hp : 0 < p) (f : Nat → Nat → Nat) (hf : ∀ a b, f a b = (a * b) % p) :
    ∀ t : Tree, Reduced p t → prod f t < p := by
  intro t
  induction t with
  | leaf x => intro h; exact h x (by simp [leaves])
  | node l r _ _ => intro _; simp only [prod, hf]; exact Nat.mod_lt _ hp

/-- Pointwise relation between equal-length lists: `x_i * y_i = 1 (mod p)`. -/
def Fwd (p : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => (x * y) % p = 1 ∧ Fwd p xs ys
  | _, _ => False

theorem Fwd_append (p : Nat) :
    ∀ (a c b d : List Nat), Fwd p a c → Fwd p b d → Fwd p (a ++ b) (c ++ d) := by
  intro a
  induction a with
  | nil => intro c b d h1 h2; cases c <;> simp_all [Fwd]
  | cons x xs ih =>
    intro c b d h1 h2
    cases c with
    | nil => simp [Fwd] at h1
    | cons y ys =>
      simp only [Fwd] at h1
      simp only [List.cons_append, Fwd]
      exact ⟨h1.1, ih ys b d h1.2 h2⟩

/-- Main invariant: if `inv` is an inverse of the root product, each leaf of the downward pass
holds the inverse of the corresponding input leaf. The singleton tree gives `down = [inv]`. -/
theorem down_inverts (p : Nat) (f : Nat → Nat → Nat) (hf : ∀ a b, f a b = (a * b) % p) :
    ∀ (t : Tree) (inv : Nat), (inv * prod f t) % p = 1 →
      Fwd p (leaves t) (down f t inv) := by
  intro t
  induction t with
  | leaf x =>
    intro inv h
    simp only [prod] at h
    simp only [leaves, down, Fwd]
    exact ⟨by rw [Nat.mul_comm]; exact h, trivial⟩
  | node l r ihl ihr =>
    intro inv h
    simp only [prod, hf] at h
    rw [Nat.mul_mod_mod] at h
    simp only [leaves, down]
    apply Fwd_append
    · apply ihl
      rw [hf, Nat.mod_mul_mod]
      rw [← h]; congr 1; grind
    · apply ihr
      rw [hf, Nat.mod_mul_mod]
      rw [← h]; congr 1; grind

/-- Excluded case: a zero leaf makes the root product 0 mod p, so no inverse exists
(`pow(cur[0], -1, p)` would fail); the theorem `down_inverts` hypothesis cannot hold. -/
theorem zero_leaf_excluded (p : Nat) (hp : 1 < p) (f : Nat → Nat → Nat)
    (hf : ∀ a b, f a b = (a * b) % p) (t : Tree) (h0 : 0 ∈ leaves t) (inv : Nat) :
    (inv * prod f t) % p ≠ 1 := by
  have hz : lprod (leaves t) = 0 := by
    clear hf
    generalize leaves t = ls at h0
    induction ls with
    | nil => simp at h0
    | cons x xs ih =>
      simp only [List.mem_cons] at h0
      rcases h0 with h | h
      · simp [lprod, ← h]
      · simp [lprod, ih h]
  have := prod_mod p f hf t
  rw [hz] at this
  intro hcon
  rw [Nat.mul_mod, this] at hcon
  simp at hcon

/-- Every multiplication performed by `np_mont_inv_tree` receives reduced arguments,
which is what `mulKernel_no_overflow` needs. -/
def Calls (p : Nat) (f : Nat → Nat → Nat) : Tree → Nat → Prop
  | leaf _, _ => True
  | node l r, inv =>
      prod f l < p ∧ prod f r < p ∧ inv < p ∧
      Calls p f l (f inv (prod f r)) ∧ Calls p f r (f inv (prod f l))

theorem calls_reduced (p : Nat) (hp : 0 < p) (f : Nat → Nat → Nat)
    (hf : ∀ a b, f a b = (a * b) % p) :
    ∀ (t : Tree), Reduced p t → ∀ inv, inv < p → Calls p f t inv := by
  intro t
  induction t with
  | leaf x => intros; trivial
  | node l r ihl ihr =>
    intro hred inv hinv
    have hl : Reduced p l := fun x hx => hred x (by simp [leaves, hx])
    have hr : Reduced p r := fun x hx => hred x (by simp [leaves, hx])
    refine ⟨prod_lt p hp f hf l hl, prod_lt p hp f hf r hr, hinv, ihl hl _ ?_, ihr hr _ ?_⟩
    · rw [hf]; exact Nat.mod_lt _ hp
    · rw [hf]; exact Nat.mod_lt _ hp

end Tree

/-- Final statement for the submitted kernel: `f = mulKernel p`. -/
theorem kernel_tree_inverts (p : Nat) (t : Tree) (inv : Nat)
    (h : (inv * Tree.prod (mulKernel p) t) % p = 1) :
    Tree.Fwd p (Tree.leaves t) (Tree.down (mulKernel p) t inv) :=
  Tree.down_inverts p (mulKernel p) (fun a b => mulKernel_correct p a b) t inv h

end Kernel
