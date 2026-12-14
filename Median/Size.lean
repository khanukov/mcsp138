import Median.CoverLength
namespace Median.Size
open Measure Straight Ports HashLength Matrix GateLength CoverLength Parity Circuit
open Wire Reduction Fixed
variable {n s : ℕ} {st : State n s}

def r0 (L : ℕ) := refBill 6 L
def r1 (L : ℕ) := refBill (shiftBill 6 L) L
def initBill (n s : ℕ) := allowBill n s (r0 (size n s)) (longBill n 6)
def prefixBill (L : ℕ) := 4+L*(r0 L+30)
def hitBill (L B : ℕ) := cutBill L (2*(L+1)+2) (hashBill L B 4) 2

theorem initBound (h : startPos n s st ≤ 2^n) : m (initTest n s st) ≤ initBill n s :=
  allowedBound (atRef (atStart 0 (by decide)) _) (longBound (atStart 1 (by decide)) n) h

theorem hitPrice {L B : ℕ} (a : Hash.Seed L) {z : Ref L} (h : R z B) (j : Fin (L+2)) :
    m (hit (constant a) z j) ≤ hitBill L B := by
  apply (hitBound a h j).trans
  unfold hitBill cutBill
  have hh : j.val ≤ L+1 := Nat.le_of_lt_succ j.isLt
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

def extBill (n s : ℕ) :=
  let L := size n s
  40+hitBill L (r0 L)+prefixBill L+initBill n s
def pairBill (n s : ℕ) :=
  let L := size n s
  100+eqBill L (r0 L) (r1 L)+hitBill L (r0 L)+hitBill L (r1 L)+
    initBill n s+allowBill n s (r1 L) (longBill n 6)
def countBill (n s : ℕ) := 30+coverBill (viabilityBill n s) (size n s) n 0 6 6 6
def selectBill (n s : ℕ) :=
  let L := size n s
  let P := sideBill n s (r0 L)
  let A := shiftBill 6 L
  let B := shiftBill 6 (n+1)
  60+prefixBill L+initBill n s+coverBill P L n n A B 6+
    coverBill P L n n (shiftBill A (firstW L)) (shiftBill B (challengeW L n))
      (shiftBill 6 (replyW L (n+1)))

theorem extBound (h : startPos n s st ≤ 2^n) (r : Coins n s) (j : depth n s) (p : Oracle.Word) :
    m (extTest n s st r j p) ≤ extBill n s := by
  have a : R (refs (Ports.start 0) (size n s)) (r0 (size n s)) := atRef (atStart _ (by decide)) _
  have := startsM a p
  have := hitPrice r a j
  have := initBound h
  simp only [extBill,extTest,both,mOp,idOp,prefixBill]
  omega

theorem pairBound (h : startPos n s st ≤ 2^n) (r : Coins n s) (j : depth n s) :
    m (pairTest n s st r j) ≤ pairBill n s := by
  let L := size n s
  have a : R (refs (Ports.start 0) L) (r0 L) := atRef (atStart _ (by decide)) _
  have b : R (refs (shift (Ports.start 0) L) L) (r1 L) := atRef (shifted (atStart _ (by decide)) L) _
  have := sameBound a b
  have := hitPrice r a j
  have := hitPrice r b j
  have := initBound h
  have := allowedBound b (longBound (atStart 1 (by decide)) n) h
  simp only [L] at *
  simp only [pairTest,pairBill,neg,both,mOp,idOp,mZero]
  omega

theorem countBound (h : startPos n s st ≤ 2^n) (v : ℕ) :
    m (countTest n s st v) ≤ countBill n s := by
  have := coverBound (viabilityBound h) (atStart 0 (by decide)) (atStart 1 (by decide))
    (atStart 2 (by decide)) n 0 v
  have := mTT (decide (2^size n s < v))
  simp only [countTest,countBill,either,mOp,idOp]
  omega

theorem selectBound (h : startPos n s st ≤ 2^n) (u : ℕ) (p : Oracle.Word) :
    m (selectTest n s st u p) ≤ selectBill n s := by
  let L := size n s
  have a : R (refs (Ports.start 0) L) (r0 L) := atRef (atStart _ (by decide)) _
  have b := shifted (atStart 0 (by decide)) L
  have c := shifted (atStart 1 (by decide)) (n+1)
  have d := atStart 2 (by decide)
  have t := coverBound (sideBound h a true) b c d n n ((2*u+2)/3)
  have f := coverBound (sideBound h a false) (shifted b (firstW L)) (shifted c (challengeW L n))
    (shifted d (replyW L (n+1))) n n ((2*u+2)/3)
  have := startsM a p
  have := initBound h
  simp only [L] at *
  simp only [selectTest,selectBill,shiftBill,prefixBill,both,mOp,idOp]
  omega

def total (n s : ℕ) :=
  let L := size n s
  let A := firstW L
  let B := challengeW L n
  let C := replyW L (n+1)
  3+2*L+(n+1)+(A+(challengeW L 0+C))+(L+(A+A)+(n+1+(B+B)+(C+C)))+
    initBill n s+extBill n s+pairBill n s+countBill n s+selectBill n s

def state : Request n s → State n s
| .feasible q | .extend q .. | .collision q .. | .countBelow q .. | .select q .. => q

theorem queryLength (r : Request n s) (pos : startPos n s (state r) ≤ 2^n) :
    (write (emit r)).length ≤ total n s := by
  have e : (write (emit r)).length = 3+wiresNeeded r + m (emit r).body := by
    have := arity r
    simp only [write,List.length_append,unaryLength,m]
    omega
  rw [e]
  cases r with
  | feasible q =>
    have := initBound (st := q) pos
    simp only [total,wiresNeeded,emit,two]
    omega
  | extend q a j p =>
    have := extBound (st := q) pos a j p
    simp only [total,wiresNeeded,emit,two]
    omega
  | collision q a j =>
    have := pairBound (st := q) pos a j
    simp only [total,wiresNeeded,emit,two]
    omega
  | countBelow q v =>
    have := countBound (st := q) pos v
    simp only [total,wiresNeeded,emit]
    omega
  | select q u p =>
    have := selectBound (st := q) pos u p
    simp only [total,wiresNeeded,emit]
    omega
end Median.Size
