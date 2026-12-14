import Median.CoverCode
import Median.Reduction

namespace Median.Matrix
open Hash Circuit Oracle Straight Ports Gates Parity CoverCode Encoding Forms
variable (n s : ℕ) (st : State n s) (r : Coins n s) (j : depth n s)

def viable : Check (size n s) := fun u _ b => allowed n s st u b
def side (y : Ref (size n s)) (smaller : Bool) : Check (size n s) :=
  fun z p b =>
    let i := number p (2^n) n
    both (allowed n s st z b)
      (both (eqw (Gates.simulate n s z i) (tt (!smaller)))
        (both (eqw (Gates.simulate n s y i) (tt smaller))
          (either (neg (ltw b i)) (eqw (Gates.simulate n s z b) (Gates.simulate n s y b)))))

theorem viableOK (x : Inputs) : Correct x n trivialBlock (viable n s st)
    (fun u _ b => ok n s st u b = true) := by
  intro u z p a j b h _ g t
  rw [viable,allowedEv h st g]

theorem sideOK {x : Inputs} {y : Ref (size n s)} {c : Code n s}
    (h : Represents x y c) (d : Bool) :
    Correct x n (shortAddr n) (side n s st y d)
      (compareRow (ok n s st) (table n s) c d) := by
  intro u z p a j b f g l t
  have ha := num g
  have m (u v : Bool) : (u.toNat == v.toNat) = (u == v) := by cases u <;> cases v <;> rfl
  simp only [side,testAnd,allowedEv f st l,testOr,testNeg,testLt,testEq,
    simNat f ha,simNat h ha,simNat f l,simNat h l,tt,evVal,m,Bool.and_eq_true,
    Bool.or_eq_true,boolNot,decide_eq_true_eq,beq_iff_eq,compareRow]
  simp [l t,ha t,imp_iff_not_or]

def initTest : E := allowed n s st (refs (Ports.start 0) (size n s)) (long n (Ports.start 1))
def extTest (p : Word) : E :=
  let z := refs (Ports.start 0) (size n s)
  both (hit (constant r) z j) (both (starts p (List.ofFn z)) (initTest n s st))
def pairTest : E :=
  let z := refs (Ports.start 0) (size n s)
  let y := refs (shift (Ports.start 0) (size n s)) (size n s)
  both (neg (same z y)) (both (hit (constant r) z j)
    (both (hit (constant r) y j) (both (initTest n s st) (allowed n s st y (long n (Ports.start 1))))))
def countTest (m : ℕ) : E :=
  either (tt (decide (2^size n s < m)))
    (checker (size n s) n 0 m (viable n s st) (Ports.start 0) (Ports.start 1) (Ports.start 2))
def selectTest (u : ℕ) (p : Word) : E :=
  let L := size n s
  let z := refs (Ports.start 0) L
  let a := shift (Ports.start 0) L
  let b := shift (Ports.start 1) (n+1)
  let c := Ports.start 2
  let m := (2*u+2)/3
  both (starts p (List.ofFn z)) (both (initTest n s st)
    (both (checker L n n m (side n s st z true) a b c)
      (checker L n n m (side n s st z false)
        (shift a (Reduction.firstW L)) (shift b (Reduction.challengeW L n))
        (shift c (Reduction.replyW L (n+1))))))

def Spec2 (q : Form2) (e : E) :=
  ∀ (x : Inputs) {a b}, Has x (Ports.start 0) q.a a → Has x (Ports.start 1) q.b b →
    (test x [] e = true ↔ q.R a b)
def Spec3 (q : Form3) (e : E) :=
  ∀ (x : Inputs) {a b c}, Has x (Ports.start 0) q.a a → Has x (Ports.start 1) q.b b →
    Has x (Ports.start 2) q.c c → (test x [] e = true ↔ q.R a b c)

theorem longEv {x : Inputs} {v : V} {i : Fin (2^n+1)} (h : Has x v (addr n) i) :
    Holds x (long n v) i.val := by
  unfold addr at h
  exact num h

theorem initSpec : Spec2 (existence n s st) (initTest n s st) := by
  intro x a b u v
  exact Iff.of_eq (congrArg (· = true) (allowedEv (vec u) st (longEv n v) []))

theorem extSpec (p : Word) : Spec2 (extension n s st r j p) (extTest n s st r j p) := by
  intro x a b u v
  rw [extTest,testAnd,Bool.and_eq_true,testAnd,Bool.and_eq_true]
  exact and_congr (hitEv (vec u) (s := r) (Nat.le_of_lt_succ j.isLt) [])
    (and_congr (prefixEv (vec u) [] p) (initSpec n s st x u v))

theorem pairSpec : Spec2 (two n s st r j) (pairTest n s st r j) := by
  intro x a b u v
  have h := vec (fst u)
  have g := vec (snd u)
  simp only [pairTest,testAnd,testNeg,Bool.and_eq_true,boolNot]
  exact and_congr (not_congr (sameEv h g []))
    (and_congr (hitEv h (s := r) (Nat.le_of_lt_succ j.isLt) [])
    (and_congr (hitEv g (s := r) (Nat.le_of_lt_succ j.isLt) [])
    (and_congr (initSpec n s st x (fst u) v)
      (Iff.of_eq (congrArg (· = true) (allowedEv g st (longEv n v) []))))))

theorem countSpec (m : ℕ) : Spec3 (Forms.threshold n s st m) (countTest n s st m) := by
  intro x a b c u v w
  rw [countTest,testOr,Bool.or_eq_true,testVal,decide_eq_true_eq]
  exact or_congr Iff.rfl (checkerEv (viableOK n s st x) u v w m [])

theorem selectSpec (U : ℕ) (p : Word) :
    Spec3 (selection n s st U p) (selectTest n s st U p) := by
  intro x a b c u v w
  have h := vec (fst u)
  simp only [selectTest,testAnd,Bool.and_eq_true]
  exact and_congr (prefixEv h [] p) (and_congr (initSpec n s st x (fst u) (fst v))
    (and_congr (checkerEv (sideOK n s st h true) (fst (snd u)) (fst (snd v)) (fst w) _ [])
      (checkerEv (sideOK n s st h false) (snd (snd u)) (snd (snd v)) (snd w) _ [])))
end Median.Matrix
