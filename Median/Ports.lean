import Median.Encoding
import Median.Straight
open Pnp3.ComplexityInterfaces
namespace Median.Ports
open Straight Hash Encoding
structure V where
  p : ℕ
  base : E

def start (p : ℕ) : V := ⟨p,.val 0⟩
def shift (v : V) (d : ℕ) : V := ⟨v.p,.op .add v.base (.val d)⟩
def offset (v : V) (j : E) (w : ℕ) : V := ⟨v.p,.op .add v.base (.op .mul j (.val w))⟩
def refs (v : V) (m : ℕ) : Ref m := fun i => .port v.p (.op .add v.base (.val i.val))
def number (v : V) (k w : ℕ) : E := .op .rem (field (refs v w) 0 w) (.val k)
def fill {m} (u : Bitstring m) (i : ℕ) : Bool := if h : i < m then u ⟨i,h⟩ else false

variable {A B : Type} {x : Inputs} {v : V}
def Has (x : Inputs) (v : V) (a : Layout A) (z : A) :=
  ∃ y : Bitstring a.width, (∀ r i, x v.p (ev x r v.base + i.val) = y i) ∧ a.parse y = z

theorem root (a : Layout A) (y : Bitstring a.width) (p : ℕ) (h : x p = fill y) :
    Has x (start p) a (a.parse y) := by
  exact ⟨y,fun r i => by simp [start,h,fill],rfl⟩

theorem fst {a : Layout A} {b : Layout B} {z : A × B} (h : Has x v (pair a b) z) :
    Has x v a z.1 := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨fun i => y (i.castAdd b.width),fun r i => hy r (i.castAdd b.width),rfl⟩
theorem snd {a : Layout A} {b : Layout B} {z : A × B} (h : Has x v (pair a b) z) :
    Has x (shift v a.width) b z.2 := by
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨fun i => y (i.natAdd a.width),fun r i => ?_,rfl⟩
  simpa [shift,ev,oper,Nat.add_assoc] using hy r (i.natAdd a.width)
theorem sub {a : Layout A} {m : ℕ} {z : Fin m → A} (h : Has x v (repeatBlock m a) z)
    {j : E} {i : Fin m} (hj : Holds x j i.val) : Has x (offset v j a.width) a (z i) := by
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨fun k => y (finProdFinEquiv (i,k)),fun r k => ?_,rfl⟩
  change _ = y (finProdFinEquiv (i,k))
  rw [← hy]
  simp [offset,ev,oper,hj r,finProdFinEquiv]
  congr 1
  ac_rfl

theorem vec {m : ℕ} {z : Vec m} (h : Has x v (vector m) z) : Represents x (refs v m) z := by
  obtain ⟨y,hy,rfl⟩ := h
  intro i r
  simp only [refs,ev,oper,hy r i]
  change (y i).toNat = (if y i then (1:Bit) else 0).val
  cases y i <;> rfl

theorem num {k w : ℕ} {p : 0 < k} {q : k ≤ 2^w} {i : Fin k}
    (h : Has x v (index k w p q) i) : Holds x (number v k w) i.val := by
  obtain ⟨y,hy,rfl⟩ := h
  have a : Has x v (vector w) ((vector w).parse y) := ⟨y,hy,rfl⟩
  intro r
  rw [number,ev,oper,fieldEv (vec a)]
  rfl
theorem bit {b : Bool} (h : Has x v Encoding.flag b) (r : List Bool) :
    test x r (.port v.p v.base) = b := by
  obtain ⟨y,hy,rfl⟩ := h
  simpa [test,ev,Encoding.flag] using hy r (0 : Fin 1)
end Median.Ports
