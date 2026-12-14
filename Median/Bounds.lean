import Median.Machine
namespace Median.Circuit
open Hash Finset
open scoped Classical
noncomputable section
variable (n s : Nat)

theorem detCalls (t : Table) (st : State n s) (ss : List Unit) :
    (machine n s (det n s) t st ss).2 ≤ (2*size n s+1)*ss.length+1 := by
  induction ss generalizing st with
  | nil => simp [machine]
  | cons u ss ih =>
    rw [machine,List.length_cons,mul_add,mul_one]
    split
    next p =>
      have c := (rebuildDSpec n s st ((nonemptySpec _ _ _).mp p)).2
      simp only [det,c]
      split
      next e =>
        have h := ih (some (unpack n s (rebuildD n s st).1,Nat.find e,t (Nat.find e)))
        omega
      simp only; omega
    simp

theorem emptyUsed {L : Nat} (f : Vec L → Table) (t : Table) (N : Nat) (ss : List (Seed L)) :
    used f t N ∅ ss = 0 := by cases ss <;> simp [used]

theorem randCalls (t : Table) (st : State n s) (inv : invariant n s t st)
    (ss : List (Coins n s)) :
    (machine n s (rebuildR n s) t st ss).2 ≤
      (2*size n s+3)*used (table n s) t (2^n) (space n s st) ss+1 := by
  classical
  induction ss generalizing st with
  | nil => simp [machine,used]
  | cons r ss ih =>
    rw [machine,used]
    by_cases p : (space n s st).Nonempty
    · obtain ⟨q,b⟩ := rebuildRSpec n s st r p
      simp only [if_pos ((nonemptySpec _ _ _).mpr p),if_pos p,q,mul_add,mul_one]
      unfold chooseR step
      by_cases h : ∃ x, pool (space n s st) r (deepest (space n s st) r) = {x}
      · have m := chosenR (space n s st) r h.choose (dif_pos h)
        let x := h.choose
        simp only [dif_pos h,Option.map,roundTrip,suffix n s t st inv h.choose m]
        by_cases e : ∃ i < 2^n, table n s x i ≠ t i
        · have first : Agree (table n s x) t (Nat.find e) :=
            fun i hi => Classical.byContradiction fun d => Nat.find_min e hi ⟨by have := Nat.find_spec e; omega,d⟩
          have recu := ih (some (x,Nat.find e,t (Nat.find e)))
            (fun y => rebuild n s x t _ (Nat.find_spec e).1 first y)
          have rv := restore n s _ t _ inv x m e
          rw [advance,dif_pos e] at rv
          unfold x at *
          simp only [dif_pos e,rv]
          unfold space at recu
          omega
        unfold x at e
        simp only [dif_neg e,emptyUsed]
        omega
      simp only [dif_neg h,Option.map]
      have := ih st inv
      omega
    simp [nonemptySpec,p]

theorem totalExpectedCalls (t : Table) (j : Nat) :
    3*(∑ u : Fin j → Coins n s, (machine n s (rebuildR n s) t none (List.ofFn u)).2) ≤
      ((2*size n s+3)*(32*(3*size n s+1))+3)*tapes (size n s) j := by
  have a := sum_le_sum (s := univ) fun u : Fin j → Coins n s => fun _ =>
    randCalls n s t none (base n s t) (List.ofFn u)
  rw [sum_add_distrib,← mul_sum,actualCost,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,smul_eq_mul,mul_one] at a
  let V := space n s none
  have b := (expected (table n s) t (2^n) V j).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (fuelBound V)))
  apply (Nat.mul_le_mul_left 3 a).trans
  rw [mul_add,mul_left_comm 3 (2*size n s+3),add_mul ((2*size n s+3)*(32*(3*size n s+1))) 3 (tapes _ _),mul_assoc (2*size n s+3)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _

theorem timeoutMCSP (t : Table) :
    let j := 32*(3*size n s+1)
    3*(∑ u : Fin j → Coins n s,
      if (machine n s (rebuildR n s) t none (List.ofFn u)).1 = none then 1 else 0) ≤
        Fintype.card (Fin j → Coins n s) := by
  simp only [randRefines]
  exact cappedSearch (table n s) t (2^n) (initial n s)
end
end Median.Circuit
