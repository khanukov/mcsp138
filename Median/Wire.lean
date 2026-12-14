import Median.Fixed

namespace Median.Wire
open Straight Fixed Oracle
-- A run of ones followed by zero encodes a constructor or a block length.
def unary (n : ℕ) : Word := List.replicate n true ++ [false]
def un : Word → Option (ℕ × Word)
  | [] => none
  | false :: r => some (0,r)
  | true :: r => (un r).map fun p => (p.1+1,p.2)

theorem unSpec (n : ℕ) (r : Word) : un (unary n ++ r) = some (n,r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change un ((List.replicate (n+1) true ++ [false]) ++ r) = _
    rw [List.replicate_succ,List.cons_append,List.cons_append,un]
    rw [unary] at ih
    rw [ih]; rfl

-- Literals use pairs (true, least significant bit) and one final false.
def numeral (n : ℕ) : Word :=
  if n = 0 then [false] else true :: (n%2 == 1) :: numeral (n/2)
termination_by n
decreasing_by omega

def readNum : Word → Option (ℕ × Word)
  | false :: r => some (0,r)
  | true :: b :: r => (readNum r).map fun p => (2*p.1+b.toNat,p.2)
  | _ => none

theorem readSpec (n : ℕ) (r : Word) : readNum (numeral n ++ r) = some (n,r) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [numeral]
    split
    next e => subst n; rfl
    rw [List.cons_append,List.cons_append,readNum,ih _ (by omega)]
    have b : (n%2 == 1).toNat = n%2 := by
      by_cases q : n%2 = 1
      · simp [q]
      · simp [show n%2 = 0 by omega]
    simp [b,Nat.div_add_mod]

theorem numLen (n k : ℕ) (h : n < 2^k) : (numeral n).length ≤ 2*k+1 := by
  induction k generalizing n with
  | zero => simp at h; simp [h,numeral]
  | succ k ih =>
    rw [numeral]
    split
    · simp
    rw [pow_succ] at h
    have := ih (n/2) (by omega)
    simp only [List.length_cons]
    omega

theorem numPos (n : ℕ) : 0 < (numeral n).length := by rw [numeral]; split <;> simp

def idOp : Op → ℕ
  | .add => 0 | .mul => 1 | .rem => 2 | .snoc => 3
  | .bit => 4 | .eq => 5 | .lt => 6 | .le => 7 | .land => 8
  | .lor => 9 | .xor => 10

def opId : ℕ → Option Op
  | 0 => some .add | 1 => some .mul | 2 => some .rem | 3 => some .snoc
  | 4 => some .bit | 5 => some .eq | 6 => some .lt | 7 => some .le | 8 => some .land
  | 9 => some .lor | 10 => some .xor | _ => none

theorem opRound (o : Op) : opId (idOp o) = some o := by cases o <;> rfl

def code : E → Word
  | .val v => unary 0 ++ numeral v
  | .port p i => unary 1 ++ numeral p ++ code i
  | .reg i => unary 2 ++ code i
  | .op o a b => unary 3 ++ unary (idOp o) ++ code a ++ code b
  | .mux a b c => unary 4 ++ code a ++ code b ++ code c
  | .push v k => unary 5 ++ code v ++ code k
  | .clear k => unary 6 ++ code k

def decode : ℕ → Word → Option (E × Word)
  | 0, _ => none
  | d+1, l => do
    let (tag,t) ← un l
    match tag with
    | 0 =>
      let (v,r) ← readNum t
      return (.val v,r)
    | 1 =>
      let (p,r) ← readNum t
      let (i,q) ← decode d r
      return (.port p i,q)
    | 2 =>
      let (i,q) ← decode d t
      return (.reg i,q)
    | 3 =>
      let (o,r) ← un t
      let c ← opId o
      let (a,q) ← decode d r
      let (b,z) ← decode d q
      return (.op c a b,z)
    | 4 =>
      let (a,q) ← decode d t
      let (b,w) ← decode d q
      let (c,z) ← decode d w
      return (.mux a b c,z)
    | 5 =>
      let (v,q) ← decode d t
      let (k,z) ← decode d q
      return (.push v k,z)
    | 6 =>
      let (k,q) ← decode d t
      return (.clear k,q)
    | _ => none

@[simp] theorem unaryLength (n : ℕ) : (unary n).length = n+1 := by simp [unary]

theorem decodeSpec (e : E) (d : ℕ) (h : (code e).length ≤ d) (r : Word) :
    decode d (code e ++ r) = some (e,r) := by
  induction e generalizing d r with
  | val v =>
    cases d with
    | zero => simp [code] at h
    | succ d => simp [code,decode,unSpec,readSpec]
  | reg i ih | clear i ih | port _ i ih =>
    simp only [code,List.length_append,unaryLength] at h
    cases d with
    | zero => omega
    | succ d =>
      have a := ih d (by omega)
      simp [code,decode,unSpec,readSpec,a]
  | op _ a b ia ib | push a b ia ib =>
    simp only [code,List.length_append,unaryLength] at h
    cases d with
    | zero => omega
    | succ d =>
      have u := ia d (by omega)
      have v := ib d (by omega)
      simp [code,decode,unSpec,opRound,u,v]
  | mux a b c ia ib ic =>
    simp only [code,List.length_append,unaryLength] at h
    cases d with
    | zero => omega
    | succ d =>
      have u := ia d (by omega)
      have v := ib d (by omega)
      have w := ic d (by omega)
      simp [code,decode,unSpec,u,v,w]

def write (q : Job) : Word := unary q.a ++ unary q.b ++ unary q.c ++ code q.body

def parse (l : Word) : Option Job := do
  let (a,r) ← un l
  let (b,t) ← un r
  let (c,u) ← un t
  let (e,w) ← decode u.length u
  if w.isEmpty then return ⟨a,b,c,e⟩ else none

theorem round (q : Job) : parse (write q) = some q := by
  have h := decodeSpec q.body _ le_rfl []
  rw [List.append_nil] at h
  simp [parse,write,unSpec,h]

def L3 (l : Word) := ∃ q, parse l = some q ∧ write q = l ∧ yes q
def L2 (l : Word) := ∃ q, parse l = some q ∧ write q = l ∧ q.c = 0 ∧ yes q

theorem direct3 {n s} (r : Reduction.Request n s) :
    L3 (write (emit r)) ↔ Reduction.answer r := by simp [L3,round,direct]
theorem direct2 {n s} (r : Reduction.Request n s) (h : (emit r).c = 0) :
    L2 (write (emit r)) ↔ Reduction.answer r := by simp [L2,round,h,direct]
end Median.Wire
