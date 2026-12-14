import Median.Measure
namespace Median.GateLength
open Wire Measure Straight Ports Gates Circuit
variable {n s B : ℕ} {z : Ref (size n s)}
def F (n s B : ℕ) := 2+(width n s+2)*(B+18)
def row (n s B : ℕ) := 500 + 20*F n s B+10*(n+s)
def checkBill (n s B : ℕ) := 100 + 3*F n s B + 2*(n+s) + s*(row n s B+15)

theorem fieldW (h : R z B) (p : ℕ) :
    m (field z p (width n s)) ≤ F n s B := by
  have := fieldM h p (width n s)
  unfold F
  rw [Nat.add_mul]
  omega
theorem fields (h : R z B) (j : ℕ) :
    m (inst n s z j).1 ≤ F n s B ∧ m (inst n s z j).2.1 ≤ F n s B ∧
      m (inst n s z j).2.2 ≤ F n s B := by
  refine ⟨?_,fieldW h _,fieldW h _⟩
  exact (fieldM h _ 2).trans (by unfold F; rw [Nat.add_mul]; omega)

theorem checkBound (h : R z B) :
    m (check n s z) ≤ checkBill n s B := by
  have c := fieldW h 0
  have o := fieldW h (width n s)
  have := lit s
  have := lit (2+n)
  unfold check checkBill
  dsimp only
  simp only [both,lew,ltw,mOp,idOp]
  -- Charge the slot loop separately.
  apply le_trans (Nat.add_le_add (le_refl _) (everyM (B := row n s B) ?_))
  · rw [List.length_range]
    omega
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨a,b,d⟩ := fields h i
  have := lit i
  have := lit (2+n+i)
  have := lit 2
  have := lit 3
  simp only [row,mMux,neg,both,either,ltw,eqw,mOp,idOp,mZero]
  omega

theorem stepBound (h : R z B) (j : ℕ) : m (step (inst n s z j)) ≤ row n s B := by
  obtain ⟨a,b,d⟩ := fields h j
  have := lit 1
  simp only [step,row,mMux,neg,both,either,eqw,mOp,idOp,mZero,mReg]
  omega

def simBill (n s B J : ℕ) :=
  50+2*n+J+F n s B + (2+n+s)*(row n s B+J+2*n+30+6)

theorem simBound (h : R z B) {a J} (ha : m a ≤ J) :
    m (Gates.simulate n s z a) ≤ simBill n s B J := by
  have := litPow n
  have := mTT false
  have := fieldW h (width n s)
  simp only [Gates.simulate,simBill,mMux,ltw,mOp,idOp,mClear]
  have p (e : E) (he : e ∈ [tt false,tt true] ++
      (List.range n).map (fun i => E.op .bit a (.val i)) ++
      (List.range s).map (fun j => step (inst n s z j))) :
      m e ≤ row n s B + J+2*n+30 := by
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at he
    rcases he with ((rfl|rfl)|⟨i,g,rfl⟩)|⟨j,_,rfl⟩
    · have := mTT false; omega
    · have := mTT true; omega
    · rw [mOp,idOp]; have := lit i; omega
    · have := stepBound h j; omega
  have k := pushed p (.reg (field z (width n s) (width n s)))
  simp only [List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil,mReg] at k
  rw [show 0+1+1 = (2:ℕ) from rfl] at k
  omega

def allowBill (n s B J : ℕ) :=
  checkBill n s B + 200 + 2*n + J + simBill n s B (2*n+2) + simBill n s B J + simBill n s 4 J

theorem allowedBound (h : R z B) {a J} (ha : m a ≤ J) {st : State n s}
    (pos : startPos n s st ≤ 2^n) : m (allowed n s st z a) ≤ allowBill n s B J := by
  have := checkBound h
  cases st with
  | none => simp only [allowed,both,mOp,idOp,allowBill]; have := mTT true; omega
  | some q =>
    rcases q with ⟨c,i,b⟩
    change i+1 ≤ 2^n at pos
    have hi : m (.val i) ≤ 2*n+2 := by rw [mVal]; have := numLen i n pos; omega
    have := simBound h hi
    have := simBound h ha
    have := simBound (n := n) (s := s) (rFixed c) ha
    have := mTT b
    simp only [allowed,both,either,lew,eqw,mOp,idOp,allowBill]
    omega
end Median.GateLength
