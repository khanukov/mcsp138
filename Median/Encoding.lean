import Median.Packing
import Complexity.Uniform.V1.PpolyDAG
open Pnp3.ComplexityInterfaces

namespace Median.Encoding
open Hash
noncomputable section
variable {A B C : Type}

-- Total decoders. A redundant encoding is safe in either polarity because
-- every object has at least one representation.
structure Layout (A : Type) where
  width : ℕ
  parse : Bitstring width → A
  onto : Function.Surjective parse

def pair (a : Layout A) (b : Layout B) : Layout (A × B) where
  width := a.width + b.width
  parse x := (a.parse (fun i => x (i.castAdd b.width)), b.parse (fun i => x (i.natAdd a.width)))
  onto := by
    rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := a.onto u
    obtain ⟨y,rfl⟩ := b.onto v
    exact ⟨Fin.append x y, by simp⟩

def repeatBlock (m : ℕ) (a : Layout A) : Layout (Fin m → A) where
  width := m * a.width
  parse x i := a.parse (fun j => x (finProdFinEquiv (i,j)))
  onto := by
    intro u
    choose f hf using (fun i => a.onto (u i))
    exact ⟨fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
      by funext i; simp [hf]⟩

def flag : Layout Bool := ⟨1,fun x => x 0,fun b => ⟨fun _ => b,rfl⟩⟩
def trivialBlock : Layout Unit := ⟨0,fun _ => (),fun _ => ⟨Fin.elim0,rfl⟩⟩

def vector (m : ℕ) : Layout (Vec m) where
  width := m
  parse x i := if x i then 1 else 0
  onto := by
    intro v
    refine ⟨fun i => decide (v i = 1),?_⟩
    funext i
    exact (show ∀ z : Bit, (if decide (z = 1) then (1:Bit) else 0) = z by decide) _

def index (k w : ℕ) (pos : 0 < k) (fits : k ≤ 2^w) : Layout (Fin k) where
  width := w
  parse x := ⟨Circuit.read ((vector w).parse x) 0 w % k,Nat.mod_lt _ pos⟩
  onto := by
    intro i
    obtain ⟨y,_,e⟩ := Packing.field (0 : Vec w) 0 w i.val (by simp) (lt_of_lt_of_le i.isLt fits)
    obtain ⟨x,rfl⟩ := (vector w).onto y
    refine ⟨x,Fin.ext ?_⟩
    change Circuit.read ((vector w).parse x) 0 w % k = i.val
    rw [e,Nat.mod_eq_of_lt i.isLt]

def addr (n : ℕ) := index (2^n+1) (n+1) (by positivity) (by
  rw [pow_succ]
  have : 0 < (2:ℕ)^n := by positivity
  omega)
def shortAddr (n : ℕ) := index (2^n) n (by positivity) le_rfl
def seed (m : ℕ) : Layout (Seed m) := pair (vector (m+m)) (vector (m+1))

structure Form2 where
  A : Type
  B : Type
  a : Layout A
  b : Layout B
  R : A → B → Prop

structure Form3 where
  A : Type
  B : Type
  C : Type
  a : Layout A
  b : Layout B
  c : Layout C
  R : A → B → C → Prop

def holds2 (q : Form2) := ∃ x, ∀ y, q.R x y
def holds3 (q : Form3) := ∃ x, ∀ y, ∃ z, q.R x y z
def raw2 (q : Form2) (x : Bitstring q.a.width) (y : Bitstring q.b.width) :=
  q.R (q.a.parse x) (q.b.parse y)
def raw3 (q : Form3) (x : Bitstring q.a.width) (y : Bitstring q.b.width)
    (z : Bitstring q.c.width) := q.R (q.a.parse x) (q.b.parse y) (q.c.parse z)

theorem binary2 (q : Form2) : holds2 q ↔ ∃ x, ∀ y, raw2 q x y := by
  unfold holds2 raw2
  rw [q.a.onto.exists]
  exact exists_congr fun _ => q.b.onto.forall

theorem binary3 (q : Form3) : holds3 q ↔ ∃ x, ∀ y, ∃ z, raw3 q x y z := by
  unfold holds3 raw3
  rw [q.a.onto.exists]
  apply exists_congr
  intro x
  rw [q.b.onto.forall]
  exact forall_congr' fun _ => q.c.onto.exists
end
end Median.Encoding
