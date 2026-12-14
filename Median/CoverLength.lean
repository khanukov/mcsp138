import Median.HashLength
namespace Median.CoverLength
open Straight Wire Hash Measure HashLength GateLength CoverCode Parity Gates Matrix Ports Circuit Prenex

-- Each expression below is built by addition and multiplication. M and
-- the coin values do not occur in the bills.
def coverBill (P : Bill) (L n w A B C : ℕ) :=
  let d := D L
  let k := numberBill (shiftBill A 1) (2*(d+2)+2) (d+2)
  let i := numberBill (shiftBill C (n+1)) (2*(d+1)+2) (d+1)
  let t := shiftBill (shiftBill C (n+1)) (d+1)
  let j := numberBill t (2*power L+2) (power L)
  let u := longBill n (shiftBill t (power L))
  let s := keyBill (indexBill (shiftBill (shiftBill A 1) (d+2)) i (d+d+(d+1))) d
  let len := d+power L*w
  let l := shiftBill B (L+w)
  let y := indexBill (shiftBill l len) i len
  let z := refBill l d
  let z' := refBill y d
  200+2*A+budgetBill L k+componentBill P L w l j u+componentBill P L w y j u+
    eqBill d z z'+cutBill d k (hashBill d z s) (hashBill d z' s)+
    P (refBill B L) (shiftBill B L) (longBill n C)

set_option maxHeartbeats 3200000 in
theorem coverBound {L A B C} {P : Bill} {f : Check L} (h : Rated f P)
    {a b c} (ha : Measure.Fits a A) (hb : Measure.Fits b B) (hc : Measure.Fits c C)
    (n w M : ℕ) : m (checker L n w M f a b c) ≤ coverBill P L n w A B C := by
  let d := D L
  have k := atNum (shifted ha 1) (lit (d+2)) (d+2)
  have i := atNum (shifted hc (n+1)) (lit (d+1)) (d+1)
  have t := shifted (shifted hc (n+1)) (d+1)
  have j := atNum t (lit (power L)) (power L)
  have u := longBound (shifted t (power L)) n
  have s := keyBound (indexed (shifted (shifted ha 1) (d+2)) i (d+d+(d+1))) d
  have l := shifted hb (L+w)
  have y := indexed (shifted l (d+power L*w)) i (d+power L*w)
  have z := atRef l d
  have z' := atRef y d
  have p1 := budgetBound L M k
  have p2 := componentBound h l j u w
  have p3 := componentBound h y j u w
  have p4 := sameBound z z'
  have p5 := cutBound k (hashBound z s) (hashBound z' s)
  have p6 := h (atRef hb L) (shifted hb L) (longBound hc n)
  have q := ha.1
  have q' := ha.2
  simp only [d,refBill,indexBill,shiftBill,numberBill,longBill] at p1 p2 p3 p4 p5 p6
  simp only [coverBill,checker,mMux,mPort,mOp,idOp,either,both,neg,mZero,refBill,indexBill,
    shiftBill,numberBill,longBill]
  omega

def viabilityBill (n s : ℕ) : Bill := fun B _ J => allowBill n s B J
def sideBill (n s Y : ℕ) : Bill := fun B V J =>
  let I := numberBill V (2*n+4) n
  200+allowBill n s B J+simBill n s B I+simBill n s Y I+J+I+simBill n s B J+simBill n s Y J

variable {n s : ℕ} {st : State n s}
theorem viabilityBound (pos : startPos n s st ≤ 2^n) :
    Rated (Matrix.viable n s st) (viabilityBill n s) :=
  fun h _ b => allowedBound h b pos

theorem sideBound (pos : startPos n s st ≤ 2^n) {q : Ref (size n s)} {Y}
    (g : R q Y) (b : Bool) : Rated (Matrix.side n s st q b) (sideBill n s Y) := by
  intro z p a B V J hz hp ha
  have i := atNum hp (litPow n) n
  have v := allowedBound hz ha pos
  have e := simBound hz i
  have f := simBound g i
  have h := simBound hz ha
  have j := simBound g ha
  have := mTT b
  have := mTT (!b)
  simp only [Matrix.side,sideBill,numberBill,both,either,neg,eqw,ltw,mOp,idOp,mZero,Ports.number] at *
  omega
end Median.CoverLength
