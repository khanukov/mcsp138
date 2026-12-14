import Median.Transcript

namespace Median.Traffic
open Hash Circuit Oracle Input Executable Transcript Fixed Wire
open scoped Classical
variable {n s B : ℕ} {I : Type}

-- The trace records strings sent to the oracle, in order. It is ghost state.
def trace (q : Box) (sel : State n s → I → Option Word × ℕ)
    (bill : Box → State n s → I → List Word) (st : State n s) (xs : Word) :
    List I → List Word
| [] => [write (emit (.feasible st))]
| r::rs =>
    let w := write (emit (.feasible st))
    w :: if q w then
      bill q st r ++ match (sel st r).1 with
      | none => trace q sel bill st xs rs
      | some p =>
        let x := unpack n s p
        readUntil (table n s x) [] [] (fun j b ys => trace q sel bill (some (x,j,b)) ys rs)
          (startPos n s st) (2^n-startPos n s st) xs
    else []

theorem readSize (a : Table) (i d : ℕ) (xs : Word) (k : ℕ → Bool → Word → List Word)
    (p : ∀ j b ys, j < i+d → Transcript.Small B (k j b ys)) :
    Transcript.Small B (readUntil a [] [] k i d xs) := by
  induction d generalizing i xs with
  | zero => cases xs <;> simp [readUntil,Transcript.Small]
  | succ d ih =>
    cases xs with
    | nil => simp [readUntil,Transcript.Small]
    | cons b xs =>
      rw [readUntil]
      split
      · exact ih _ _ (fun j b ys l => p j b ys (by omega))
      · exact p _ _ _ (by omega)

theorem readLength (a : Table) (i d : ℕ) (xs : Word) (k : ℕ → Bool → Word → List Word) :
    (readUntil a [] [] k i d xs).length =
      readUntil a 0 0 (fun j b ys => (k j b ys).length) i d xs := by
  induction d generalizing i xs with
  | zero => cases xs <;> rfl
  | succ d ih =>
    cases xs with
    | nil => rfl
    | cons b xs => rw [readUntil,readUntil]; split; exact ih _ _; rfl

variable {q : Box} {sel : State n s → I → Option Word × ℕ}
    {bill : Box → State n s → I → List Word}

theorem bounded (h : Accounts q sel bill) (st : State n s) (xs : Word) (rs : List I)
    (pos : startPos n s st ≤ 2^n) :
    Transcript.Small (Size.total n s) (trace q sel bill st xs rs) := by
  induction rs generalizing st xs with
  | nil =>
    intro w hw
    rw [trace,List.mem_singleton] at hw
    subst w
    exact Size.queryLength (.feasible st) pos
  | cons r rs ih =>
    rw [trace]
    intro w hw
    rcases List.mem_cons.mp hw with e | hw
    · subst w
      exact Size.queryLength (.feasible st) pos
    split at hw
    · revert hw
      apply join (h st r pos).2
      split
      · exact ih _ _ pos
      apply readSize
      intro j b ys l
      exact ih _ _ (show j+1 ≤ 2^n by omega)
    contradiction

theorem count (h : Accounts q sel bill) (hq : ∀ st, feasible n s q st = true ↔ nonemptyQ n s st)
    (t : Table) (st : State n s) (xs : Word) (rs : List I)
    (len : startPos n s st + xs.length = 2^n) (a : aligned t (startPos n s st) xs) :
    (trace q sel bill st xs rs).length = (machine n s sel t st rs).2 := by
  induction rs generalizing st xs with
  | nil => simp [trace,machine]
  | cons r rs ih =>
    have pos : startPos n s st ≤ 2^n := by omega
    have p : q (write (emit (.feasible st))) = true ↔ nonemptyQ n s st := hq st
    simp only [trace,machine,List.length_cons,p]
    split
    · rw [List.length_append,(h st r pos).1]
      cases e : (sel st r).1 with
      | none => simp only [ih _ _ len a]; omega
      | some w =>
        let x := unpack n s w
        simp only
        rw [readLength,Input.readSpec _ t _ _ _
            (fun j => (machine n s sel t (some (x,j,t j)) rs).2) _ _ _
            (by omega) a,scanRefines]
        · by_cases m : ∃ i, miss n s t st (unpack n s w) i
          · simp only [dif_pos m,x]; omega
          · simp only [dif_neg m]; omega
        intro j b ys l eb ay
        subst b
        exact ih _ _ (show j+1+ys.length = 2^n by omega) ay
    · rfl

def detLog (n s : ℕ) (q : Box) (xs : Word) :=
  trace q (Executable.chooseD n s q) billD none xs (List.replicate (3*size n s+1) ())
def randLog (n s : ℕ) (q : Box) (xs : Word) (rs : List (Coins n s)) :=
  trace q (Executable.chooseR n s q) billR none xs rs

theorem detTraffic (n s : ℕ) (xs : Word) (len : xs.length = 2^n) :
    volume (detLog n s box3 xs) ≤ ((2*size n s+1)*(3*size n s+1)+1)*Size.total n s := by
  let t := fun j => xs.getD j false
  have p (st) : feasible n s box3 st = true ↔ nonemptyQ n s st := by
    simp [feasible,call3,Reduction.answer]
  unfold detLog
  apply (volumeLe (bounded (billDSpec n s box3) _ _ _ (Nat.zero_le _))).trans
  rw [count (billDSpec n s box3) p t _ _ _ (by simp [startPos,len])
    (fun i _ => by simp [startPos,t]),chooseDSpec]
  exact Nat.mul_le_mul_right _ (mainDet n s t).2.2

theorem randomTraffic (n s : ℕ) (xs : Word) (len : xs.length = 2^n) (j : ℕ) :
    3*(∑ u : Fin j → Coins n s, volume (randLog n s box2 xs (List.ofFn u))) ≤
      ((2*size n s+3)*(32*(3*size n s+1))+3)*tapes (size n s) j*Size.total n s := by
  let t := fun j => xs.getD j false
  have p (st) : feasible n s box2 st = true ↔ nonemptyQ n s st := by
    rw [feasible,call2 _ _ _ rfl,decide_eq_true_eq]
    rfl
  have b (rs : List (Coins n s)) :
      volume (randLog n s box2 xs rs) ≤
        (machine n s (rebuildR n s) t none rs).2*Size.total n s := by
    unfold randLog
    apply (volumeLe (bounded (billRSpec n s box2) _ _ _ (Nat.zero_le _))).trans
    rw [count (billRSpec n s box2) p t _ _ _ (by simp [startPos,len])
        (fun i _ => by simp [startPos,t]),chooseRSpec]
  apply (Nat.mul_le_mul_left 3 (Finset.sum_le_sum (s := Finset.univ)
    (fun u : Fin j → Coins n s => fun _ => b (List.ofFn u)))).trans
  rw [← Finset.sum_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (totalExpectedCalls n s t j)
end Median.Traffic
