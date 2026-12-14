import Median.Straight
import Median.Queries

namespace Median.Gates
open Straight Circuit Hash
variable {n s : ℕ} {x : Inputs} {z : Ref (size n s)} {v : Code n s}

def inst (n s : ℕ) (u : Ref (size n s)) (j : ℕ) : E × E × E :=
  let w := width n s
  let p := 2*w+j*(2+2*w)
  (field u p 2,field u (p+2) w,field u (p+2+w) w)

def check (n s : ℕ) (u : Ref (size n s)) : E :=
  let w := width n s
  let c := field u 0 w
  let o := field u w w
  both (both (lew c (.val s)) (ltw o (.op .add (.val (2+n)) c)))
    (every (List.range s) fun i =>
      let g := inst n s u i
      let top := E.val (2+n+i)
      .mux (ltw (.val i) c)
        (both (both (both (ltw g.1 (.val 3)) (ltw g.2.1 top)) (ltw g.2.2 top))
          (either (neg (eqw g.1 (.val 2))) (eqw g.2.2 (.val 0))))
        (both (both (eqw g.1 (.val 0)) (eqw g.2.1 (.val 0))) (eqw g.2.2 (.val 0))))

theorem checkEv (h : Represents x z v) (r : List Bool) :
    test x r (check n s z) = valid n s v := by
  simp only [check,testAnd,testLe,testLt,evVal,everyEv,ev,oper,fieldEv h,valid,count,out]
  congr 1
  apply congrArg (List.all (List.range s))
  funext j
  simp [inst,testMux,testLt,testEq,testOr,testNeg,testAnd,fieldEv h,slot,bne]

def step (g : E × E × E) : E :=
  let a := E.reg g.2.1
  let b := E.reg g.2.2
  .mux (eqw g.1 (.val 0)) (both a b)
    (.mux (eqw g.1 (.val 1)) (either a b) (neg a))

theorem stepEv (h : Represents x z v) (r : List Bool) (j : ℕ) :
    test x r (step (inst n s z j)) = gate (slot n s v j) r := by
  simp only [step,inst,testMux,testEq,evVal,fieldEv h,testAnd,testOr,testNeg,gate,slot]
  simp [-flagZero,test,ev,fieldEv h]

def pushAll (l : List E) (k : E) := l.foldr E.push k

theorem pushing (x : Inputs) (r : List Bool) (l : List E) (k : E) :
    ev x r (pushAll l k) = ev x (l.foldl (fun w e => w ++ [test x w e]) r) k := by
  induction l generalizing r with
  | nil => rfl
  | cons e l ih =>
    change ev x (r ++ [test x r e]) (pushAll l k) = _
    rw [ih]; rfl

def simulate (n s : ℕ) (u : Ref (size n s)) (a : E) : E :=
  let bits := (List.range n).map fun i => E.op .bit a (.val i)
  let gs := (List.range s).map fun j => step (inst n s u j)
  let outReg := E.reg (field u (width n s) (width n s))
  .mux (ltw a (.val (2^n))) (.clear (pushAll ([tt false,tt true] ++ bits ++ gs) outReg))
    (tt false)

theorem inputsEv {a : E} {i : ℕ} (ha : Holds x a i) (l : List ℕ) (r : List Bool) :
    (l.map fun j => E.op .bit a (.val j)).foldl (fun w e => w ++ [test x w e]) r =
    r ++ l.map (Nat.testBit i) := by
  induction l generalizing r with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    simp [test,ev,oper,ha _]

theorem gatesEv (h : Represents x z v) (l : List ℕ) (r : List Bool) :
    (l.map fun j => step (inst n s z j)).foldl (fun w e => w ++ [test x w e]) r =
    l.foldl (fun w j => w ++ [gate (slot n s v j) w]) r := by
  induction l generalizing r with
  | nil => rfl
  | cons j l ih => simp [ih,stepEv h]

theorem simEv (h : Represents x z v) {a : E} {i : ℕ} (ha : Holds x a i) (r : List Bool) :
    test x r (simulate n s z a) = table n s v i := by
  rw [simulate,testMux,testLt,ha,evVal,table]
  simp only [decide_eq_true_eq,testVal]
  split
  · unfold test
    rw [ev,pushing,List.foldl_append,List.foldl_append,gatesEv h,inputsEv ha,ev,fieldEv h,flagBit]
    rfl
  · rfl

def allowed (n s : ℕ) (st : State n s) (u : Ref (size n s)) (j : E) :=
  both (check n s u) (match st with
  | none => tt true
  | some (c,i,b) =>
    both (eqw (simulate n s u (.val i)) (tt b))
      (either (lew (.val i) j) (eqw (simulate n s u j) (simulate n s (fixed c) j))))

theorem simNat (h : Represents x z v) {a : E} {i : ℕ} (ha : Holds x a i) (r : List Bool) :
    ev x r (simulate n s z a) = (table n s v i).toNat := by
  rw [simulate,ev,ltw,ev,ha r,evVal,oper,flagBit,table]
  simp only [decide_eq_true_eq]
  split
  · rw [ev,pushing,List.foldl_append,List.foldl_append,gatesEv h,inputsEv ha,ev,fieldEv h]
    rfl
  · rfl

theorem allowedEv (h : Represents x z v) (st : State n s) {a : E} {i : Fin (2^n+1)}
    (ha : Holds x a i.val) (r : List Bool) :
    test x r (allowed n s st z a) = ok n s st v i := by
  have b (u v : Bool) : (u.toNat == v.toNat) = (u == v) := by cases u <;> cases v <;> rfl
  cases st with
  | none => simp [allowed,checkEv h,ok]
  | some st =>
    rcases st with ⟨c,j,e⟩
    have hj : Holds x (.val j) j := fun _ => rfl
    simp only [allowed,testAnd,checkEv h,testOr,testEq,testLe,evVal,simNat h hj,simNat h ha,
      simNat (fixedRep x c) ha,ha r,tt,b,ok]
end Median.Gates
