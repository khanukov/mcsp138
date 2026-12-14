import Complexity.DagGadgets
import Median.Main
open Pnp3.ComplexityInterfaces Pnp3.ComplexityInterfaces.DagCircuit
namespace Median.Synthesis
noncomputable section

-- A binary multiplexer tree with arbitrary circuits at its leaves.
def tree {n : ℕ} : (a : ℕ) → (Fin a → Fin n) → (Bitstring a → DagCircuit n) → DagCircuit n
| 0, _, leaves => leaves Fin.elim0
| a+1, idx, leaves =>
    substInputs muxCircuit ![inputProj (idx 0),
      tree a (fun i => idx i.succ) (fun x => leaves (Fin.cons true x)),
      tree a (fun i => idx i.succ) (fun x => leaves (Fin.cons false x))]

theorem treeEval {n a : ℕ} (idx : Fin a → Fin n) (leaf : Bitstring a → DagCircuit n)
    (x : Bitstring n) :
    eval (tree a idx leaf) x = eval (leaf (fun i => x (idx i))) x := by
  induction a with
  | zero =>
    have e : (Fin.elim0 : Bitstring 0) = fun i => x (idx i) := funext fun i => Fin.elim0 i
    rw [tree,e]
  | succ a ih =>
    rw [tree,eval_substInputs,eval_muxCircuit]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Matrix.cons_val_succ,eval_inputProj,ih]
    have e := Fin.cons_self_tail (fun i => x (idx i))
    unfold Fin.tail at e
    cases h : x (idx 0) <;> simp [h,ih] at e ⊢ <;> rw [e]

theorem treeCost {n a c : ℕ} (idx : Fin a → Fin n) (leaf : Bitstring a → DagCircuit n)
    (bound : ∀ z, (leaf z).gates ≤ c) :
    (tree a idx leaf).gates + 4 ≤ (c+4)*2^a := by
  induction a with
  | zero => simp [tree]; exact bound _
  | succ a ih =>
    have u := ih (fun i => idx i.succ) (fun x => leaf (Fin.cons true x)) (fun x => bound _)
    have v := ih (fun i => idx i.succ) (fun x => leaf (Fin.cons false x)) (fun x => bound _)
    rw [tree,pow_succ]
    change (bundleOfFamily 3 _).gates + muxCircuit.gates + 4 ≤ _
    rw [bundleOfFamily_gates]
    simp [Fin.sum_univ_succ, inputProj]
    rw [← Nat.mul_assoc]
    omega

abbrev Blocks (a : ℕ) := Bitstring a → Bool
def allIdx (a : ℕ) := Fintype.equivFin (Blocks a)
def bank {n a : ℕ} (idx : Fin a → Fin n) :=
  bundleOfFamily (Fintype.card (Blocks a)) fun i =>
    tree a idx (fun z => constCircuit n (((allIdx a).symm i) z))

theorem bankEval {n a : ℕ} (idx : Fin a → Fin n) (g : Blocks a) (x : Bitstring n) :
    (bank idx).evalOutput (allIdx a g) x = g (fun i => x (idx i)) := by
  unfold bank
  rw [evalOutput_bundleOfFamily,treeEval]
  simp

theorem bankCost {n a : ℕ} (idx : Fin a → Fin n) :
    (bank idx).gates ≤ 2^(2^a) * (5*2^a) := by
  unfold bank
  rw [bundleOfFamily_gates]
  apply le_trans (b := ∑ _i : Fin (Fintype.card (Blocks a)), 5*2^a)
  · apply Finset.sum_le_sum
    intro i _
    exact le_trans (Nat.le_add_right _ 4) (treeCost (c := 1) idx _ (fun _ => le_rfl))
  simp [Blocks,Bitstring,Pnp3.Internal.PsubsetPpoly.Complexity.Bitstring,
    Pnp3.Internal.PsubsetPpoly.Boolcube.Bitstring,Fintype.card_fun]

def columns {n a b : ℕ} (lo : Fin a → Fin n) (hi : Fin b → Fin n)
    (f : Bitstring b → Blocks a) :=
  substInputsWithBundle
    (tree b (fun j => Fin.castAdd (Fintype.card (Blocks a)) (hi j))
       (fun z => inputProj (Fin.natAdd n ((allIdx a) (f z)))))
    (passthroughBundle (bank lo))

theorem columnsEval {n a b : ℕ} (lo : Fin a → Fin n) (hi : Fin b → Fin n)
    (f : Bitstring b → Blocks a) (x : Bitstring n) :
    eval (columns lo hi f) x = f (fun i => x (hi i)) (fun i => x (lo i)) := by
  unfold columns
  rw [eval_substInputsWithBundle,treeEval,eval_inputProj]
  simp only [evalOutput_passthroughBundle_input,evalOutput_passthroughBundle_output,bankEval]

theorem columnsCost {n a b : ℕ} (lo : Fin a → Fin n) (hi : Fin b → Fin n)
    (f : Bitstring b → Blocks a) :
    (columns lo hi f).gates ≤ 2^(2^a)*(5*2^a) + 4*2^b := by
  unfold columns
  apply Nat.add_le_add (bankCost lo)
  exact le_trans (Nat.le_add_right _ 4) (treeCost (c := 0) _ _ (fun _ => le_rfl))
end
end Median.Synthesis
