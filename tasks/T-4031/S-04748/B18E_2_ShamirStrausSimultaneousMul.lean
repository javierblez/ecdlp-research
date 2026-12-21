import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace B18E_2

def bitVal (b : Bool) : ℕ := if b then 1 else 0

/-- MSB-first binary scalar evaluation from accumulator `k`. -/
def evalBitsAux (k : ℕ) : List Bool → ℕ
  | [] => k
  | b :: bs => evalBitsAux (2 * k + bitVal b) bs

def evalBits (bs : List Bool) : ℕ := evalBitsAux 0 bs

/-- Precomputed 2-bit joint lookup in `{0, P, Q, P + Q}` for Shamir's trick. -/
def shamirLookup {G : Type*} [AddCommGroup G] (P Q : G) : Bool × Bool → G
  | (false, false) => 0
  | (true, false)  => P
  | (false, true)  => Q
  | (true, true)   => P + Q

/-- MSB-first Shamir-Straus simultaneous ladder computing `k • P + l • Q` with 1 doubling per bit. -/
def shamirAux {G : Type*} [AddCommGroup G] (P Q : G) (acc : G) : List (Bool × Bool) → G
  | [] => acc
  | bp :: rest => shamirAux P Q (acc + acc + shamirLookup P Q bp) rest

def shamirMul {G : Type*} [AddCommGroup G] (P Q : G) (bits : List (Bool × Bool)) : G :=
  shamirAux P Q 0 bits

private lemma lookup_eq {G : Type*} [AddCommGroup G] (P Q : G) (bp : Bool × Bool) :
    shamirLookup P Q bp = bitVal bp.1 • P + bitVal bp.2 • Q := by
  rcases bp with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [shamirLookup, bitVal, one_nsmul]

/-- Exact inductive invariant of the Shamir-Straus simultaneous binary ladder over ANY `AddCommGroup G`. -/
theorem shamirAux_correct {G : Type*} [AddCommGroup G] (P Q : G) :
    ∀ (bits : List (Bool × Bool)) (k l : ℕ),
      shamirAux P Q (k • P + l • Q) bits =
        evalBitsAux k (bits.map Prod.fst) • P + evalBitsAux l (bits.map Prod.snd) • Q
  | [], k, l => rfl
  | bp :: rest, k, l => by
      simp only [shamirAux, List.map_cons, evalBitsAux]
      have hstep : (k • P + l • Q) + (k • P + l • Q) + shamirLookup P Q bp =
          (2 * k + bitVal bp.1) • P + (2 * l + bitVal bp.2) • Q := by
        rw [lookup_eq, add_nsmul, add_nsmul, two_mul, add_nsmul, two_mul, add_nsmul]
        abel
      rw [hstep]
      exact shamirAux_correct P Q rest (2 * k + bitVal bp.1) (2 * l + bitVal bp.2)

/-- Top-level Shamir-Straus simultaneous multi-scalar multiplication theorem over ANY `AddCommGroup G`:
    `shamirMul P Q bits = (evalBits (bits.map Prod.fst)) • P + (evalBits (bits.map Prod.snd)) • Q`. -/
theorem shamir_straus_correct {G : Type*} [AddCommGroup G] (P Q : G) (bits : List (Bool × Bool)) :
    shamirMul P Q bits =
      evalBits (bits.map Prod.fst) • P + evalBits (bits.map Prod.snd) • Q := by
  unfold shamirMul evalBits
  have h0 : (0 : G) = (0 : ℕ) • P + (0 : ℕ) • Q := by simp
  rw [h0]
  exact shamirAux_correct P Q bits 0 0

end B18E_2
