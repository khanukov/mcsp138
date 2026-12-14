import Median.Tapes
namespace Median.Circuit
open Hash Finset
open scoped Classical

def width (n s : Nat) := (n+s+1).log2 + 1
def size (n s : Nat) := 2*width n s + s*(2+2*width n s)
theorem fits (n s : Nat) : n+s+1 < 2^width n s := Nat.lt_log2_self

def read {L : Nat} (x : Vec L) (off : Nat) : Nat → Nat
| 0 => 0
| j+1 => 2*read x off j + if h : off+j < L then (x ⟨off+j,h⟩).val else 0

structure Slot where
  op : Nat
  a : Nat
  b : Nat

variable (n s : Nat)
abbrev Code := Vec (size n s)

def slot (x : Code n s) (i : Nat) : Slot :=
  let w := width n s
  let p := 2*w + i*(2+2*w)
  ⟨read x p 2,read x (p+2) w,read x (p+2+w) w⟩

def count (x : Code n s) := read x 0 (width n s)
def out (x : Code n s) := read x (width n s) (width n s)
def valid (x : Code n s) : Bool :=
  decide (count n s x ≤ s) && decide (out n s x < 2+n+count n s x) &&
  (List.range s).all fun i =>
    let g := slot n s x i
    if i < count n s x then
      decide (g.op < 3) && decide (g.a < 2+n+i) && decide (g.b < 2+n+i) &&
        (g.op != 2 || g.b == 0)
    else g.op == 0 && g.a == 0 && g.b == 0

-- Wires 0 and 1 are constants. Wires 2..n+1 are low-to-high input bits.
def gate (g : Slot) (w : List Bool) : Bool :=
  let a := w.getD g.a false
  let b := w.getD g.b false
  if g.op = 0 then a && b else if g.op = 1 then a || b else !a

def table (x : Code n s) (i : Nat) : Bool :=
  if i < 2^n then
    let base := [false,true] ++ (List.range n).map (Nat.testBit i)
    let w := (List.range s).foldl (fun w j => w ++ [gate (slot n s x j) w]) base
    w.getD (out n s x) false
  else false

theorem padded (x : Code n s) (i : Nat) (h : 2^n ≤ i) : table n s x i = false :=
  if_neg (by omega)

theorem bounded (x : Code n s) (h : valid n s x = true) :
    count n s x ≤ s ∧ out n s x < 2+n+count n s x := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

def ok (st : Option (Code n s × Nat × Bool)) (x : Code n s) (j : Fin (2^n+1)) : Bool :=
  valid n s x && match st with
  | none => true
  | some (c,i,b) => (table n s x i == b) && (decide (i ≤ j.val) || table n s x j == table n s c j)

noncomputable def initial := viable (ok n s none)

theorem initialMem (x : Code n s) : x ∈ initial n s ↔ valid n s x = true := by
  rw [initial,viableMem]
  simp [ok]

theorem rebuild (c : Code n s) (t : Table) (i : Nat) (b : i < 2^n)
    (p : Agree (table n s c) t i) (x : Code n s) :
    x ∈ viable (ok n s (some (c,i,t i))) ↔ valid n s x = true ∧ Agree (table n s x) t (i+1) := by
  rw [viableMem,replacement p]
  simp only [ok,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(h 0).1,fun j hj => (h ⟨j,by omega⟩).2.2.resolve_left (by simp; omega),(h 0).2.1⟩
  rintro ⟨a,u,e⟩ j
  exact ⟨a,e,or_iff_not_imp_left.mpr fun z => u _ (by omega)⟩

theorem restore (v : Space (size n s)) (t : Table) (a : Nat)
    (inv : ∀ x, x ∈ v ↔ valid n s x = true ∧ Agree (table n s x) t a)
    (c : Code n s) (m : c ∈ v) (e : ∃ i < 2^n, table n s c i ≠ t i) :
    advance v (table n s) t (2^n) c =
      viable (ok n s (some (c,Nat.find e,t (Nat.find e)))) := by
  classical
  have z := Nat.find_spec e
  have le : a ≤ Nat.find e := Nat.le_of_not_lt fun h => z.2 (((inv c).mp m).2 _ h)
  have p : Agree (table n s c) t (Nat.find e) := fun j hj =>
    Classical.byContradiction fun d => Nat.find_min e hj ⟨by omega,d⟩
  rw [advance,dif_pos e]
  ext x
  rw [mem_filter,rebuild n s c t _ z.1 p,inv]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun j hj => h.2 j (by omega)⟩,h.2⟩⟩

def correct (t : Table) : Option (Option (Code n s)) → Prop
| none => True
| some none => ∀ x, valid n s x = true → ¬Agree (table n s x) t (2^n)
| some (some x) => valid n s x = true ∧ count n s x ≤ s ∧ Agree (table n s x) t (2^n)

theorem decode (t : Table) (r : Option (Option (Code n s)))
    (h : sound (initial n s) (table n s) t (2^n) r) : correct n s t r := by
  match r with
  | none => trivial
  | some none => exact fun x v => h x ((initialMem n s x).mpr v)
  | some (some x) =>
    have v := (initialMem n s x).mp h.1
    exact ⟨v,(bounded n s x v).1,h.2⟩

theorem searchMCSP (t : Table) :
    let r := drive (fun v _ => chooseD v (table n s)) (table n s) t (2^n) (initial n s)
      (List.replicate (3*size n s+1) ())
    r ≠ none ∧ correct n s t r := by
  obtain ⟨a,b⟩ := deterministicSearch (table n s) t (2^n) (initial n s)
  exact ⟨a,decode _ _ _ _ b⟩

theorem zeroError (t : Table) (ss : List (Seed (size n s))) :
    correct n s t (drive chooseR (table n s) t (2^n) (initial n s) ss) :=
  decode _ _ _ _ (randomizedSearch _ _ _ _ _)

end Median.Circuit
