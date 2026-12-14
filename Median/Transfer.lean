import Median.Packing
import Median.Synthesis

open Pnp3.ComplexityInterfaces
namespace Median.Transfer
open Circuit Packing
variable {n s k : ℕ}

def index : DagWire n k → ℕ
  | .input i => 2+i.val
  | .gate j => 2+n+j.val

theorem indexLt (w : DagWire n k) : index w < 2+n+k := by
  cases w <;> simp only [index] <;> omega

def encode : DagGate n k → Slot
  | .const b => ⟨1,b.toNat,b.toNat⟩
  | .and a b => ⟨0,index a,index b⟩
  | .or a b => ⟨1,index a,index b⟩
  | .not a => ⟨2,index a,0⟩

def slots (C : DagCircuit n) (i : ℕ) :=
  if h : i < C.gates then encode (C.gate ⟨i,h⟩) else (⟨0,0,0⟩ : Slot)

theorem structureOK (g : DagGate n k) :
    (encode g).op < 3 ∧ (encode g).a < 2+n+k ∧ (encode g).b < 2+n+k ∧
      ((encode g).op = 2 → (encode g).b = 0) := by
  cases g with
  | const b => cases b <;> simp [encode]; omega
  | not a => simp [encode,indexLt]
  | and a b | or a b => simp [encode,indexLt]

theorem realizes (C : DagCircuit n) (le : C.gates ≤ s) :
    ∃ x : Code n s, valid n s x = true ∧ out n s x = index C.output ∧
      ∀ i < s, slot n s x i = slots C i := by
  have f := fits n s
  have fit (i : ℕ) (hi : i < s) : Fits (width n s) (slots C i) := by
    unfold slots Fits
    split
    next h =>
      obtain ⟨a,b,c,_⟩ := structureOK (C.gate ⟨i,h⟩)
      exact ⟨by omega,by omega,by omega⟩
    simp
  obtain ⟨x,a,b,c⟩ := pack n s _ _ (slots C) le (indexLt C.output) fit
  refine ⟨x,?_,b,c⟩
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,a,b]
  refine ⟨⟨le,indexLt _⟩,fun i hi => ?_⟩
  simp only [c i hi,slots]
  by_cases h : i < C.gates
  · obtain ⟨u,v,w,d⟩ := structureOK (C.gate ⟨i,h⟩)
    simp [h,u,v,w]
    exact or_iff_not_imp_left.mpr fun e => d (Classical.byContradiction e)
  simp [h]

def bits (n i : ℕ) : Bitstring n := fun j => i.testBit j

def values (x : Code n s) (i j : ℕ) :=
  (List.range j).foldl (fun w k => w ++ [Circuit.gate (slot n s x k) w])
    ([false,true] ++ (List.range n).map (Nat.testBit i))

theorem nextVal (x : Code n s) (i j : ℕ) :
    values x i (j+1) = values x i j ++ [Circuit.gate (slot n s x j) (values x i j)] := by
  simp [values,List.range_succ]

theorem lengthVal (x : Code n s) (i j : ℕ) : (values x i j).length = 2+n+j := by
  induction j with
  | zero => simp [values]; omega
  | succ j ih => rw [nextVal,List.length_append,ih]; simp [add_assoc]

theorem stable (x : Code n s) (i j l q : ℕ) (h : j ≤ l) (b : q < 2+n+j) :
    (values x i l).getD q false = (values x i j).getD q false := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ a ha ih =>
    rw [← ih,nextVal,List.getD_eq_getElem?_getD,List.getElem?_append_left
      (by rw [lengthVal]; omega),List.getD_eq_getElem?_getD]

theorem constVal (x : Code n s) (i j : ℕ) (b : Bool) :
    (values x i j).getD b.toNat false = b := by
  rw [stable x i 0 j _ (by omega) (by cases b <;> simp; omega)]
  cases b <;> rfl

theorem inputVal (x : Code n s) (i j : ℕ) (u : Fin n) :
    (values x i j).getD (2+u.val) false = bits n i u := by
  rw [stable x i 0 j _ (by omega) (by omega)]
  change ([false,true] ++ (List.range n).map (Nat.testBit i)).getD _ _ = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
  simp [List.getElem?_eq_getElem,u.isLt,bits]

theorem gateVal (x : Code n s) (i j l : ℕ) (h : j < l) :
    (values x i l).getD (2+n+j) false =
      Circuit.gate (slot n s x j) (values x i j) := by
  rw [stable x i (j+1) l _ h (by omega),nextVal,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [lengthVal])]
  simp [lengthVal]

theorem evalAt (x : Code n s) (C : DagCircuit n) (le : C.gates ≤ s)
    (slotsOK : ∀ j < s, slot n s x j = slots C j) (i : ℕ)
    (j : ℕ) (hj : j < C.gates) :
    (values x i j).getD (2+n+j) false = false ∧
    Circuit.gate (slot n s x j) (values x i j) =
      DagCircuit.eval.evalGateAt C (bits n i) j hj := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    constructor
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,lengthVal]
    have ww (w : DagWire n j) :
        (values x i j).getD (index w) false = (match w with
          | .input u => bits n i u
          | .gate u => DagCircuit.eval.evalGateAt C (bits n i) u.val (lt_trans u.isLt hj)) := by
      cases w with
      | input u => exact inputVal x i j u
      | gate u => exact (gateVal x i _ _ u.isLt).trans (ih _ u.isLt (lt_trans u.isLt hj)).2
    rw [slotsOK _ (by omega),slots,dif_pos hj,DagCircuit.eval.evalGateAt]
    cases C.gate ⟨j,hj⟩ with
    | const b => simp [-List.getD_eq_getElem?_getD,Circuit.gate,encode,constVal]
    | not a => simp [-List.getD_eq_getElem?_getD,Circuit.gate,encode,ww]; cases a <;> rfl
    | and a b | or a b => simp [-List.getD_eq_getElem?_getD,Circuit.gate,encode,ww]; cases a <;> cases b <;> rfl

theorem transfer (C : DagCircuit n) (le : C.gates ≤ s) :
    ∃ x : Code n s, valid n s x = true ∧
      ∀ i < 2^n, table n s x i = DagCircuit.eval C (bits n i) := by
  obtain ⟨x,v,b,h⟩ := realizes C le
  refine ⟨x,v,fun i hi => ?_⟩
  rw [table,if_pos hi,b]
  change (values x i s).getD (index C.output) false = _
  unfold DagCircuit.eval
  cases C.output with
  | input u => exact inputVal x i s u
  | gate j => exact (gateVal x i _ _ (lt_of_lt_of_le j.isLt le)).trans (evalAt x C le h i _ j.isLt).2
end Median.Transfer
