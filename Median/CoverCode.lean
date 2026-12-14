import Median.Parity
import Median.Prenex

namespace Median.CoverCode
open Hash Prenex Straight Ports Parity
variable {L n : ℕ} {W : Type} {x : Inputs}
abbrev Addr (n : ℕ) := Fin (2^n+1)
abbrev Check (L : ℕ) := Ref L → V → E → E
def Correct (x : Inputs) (n : ℕ) (w : Encoding.Layout W) (f : Check L)
    (R : Vec L → W → Addr n → Prop) :=
  ∀ {u z p a j b}, Represents x z u → Has x p w a → Holds x j (Fin.val (b : Addr n)) →
    ∀ r, Straight.test x r (f z p j) = true ↔ R u a b

def long (n : ℕ) (p : V) := number p (2^n+1) (n+1)

def component (L w : ℕ) (f : Check L) (p : V) (j a : E) : E :=
  let row := offset p j L
  let wit := offset (shift p (D L)) j w
  f (refs row L) wit a

theorem compEv {w : Encoding.Layout W} {f : Check L} {R : Vec L → W → Addr n → Prop}
    (hf : Correct x n w f R) {p : V} {v : Row L W}
    (h : Has x p (Encoding.pair (Encoding.vector (D L)) (Encoding.repeatBlock (power L) w)) v)
    {j a : E} {i : Fin (power L)} {b : Addr n}
    (hj : Holds x j i.val) (ha : Holds x a b.val) (r : List Bool) :
    Straight.test x r (component L w.width f p j a) = true ↔ tensor R (power L) v.1 v.2 (i,b) := by
  have hz : Represents x (refs (offset p j L) L) ((flatten L (power L)).symm v.1 i) := by
    intro k t
    have e := vec (fst h) (finProdFinEquiv (i,k)) t
    change _ = (v.1 (finProdFinEquiv (i,k))).val
    rw [← e]
    simp [refs,offset,ev,oper,hj t,finProdFinEquiv]
    congr 2
    ac_rfl
  exact hf hz (sub (snd h) hj) ha r

-- The only exponential in a generated test is on the generator side.
-- Each term in this range contributes a single constant truth bit.
def budget (L M : ℕ) (k : E) :=
  every (List.range (D L+2)) fun i =>
    either (neg (eqw k (.val i))) (tt (decide ((D L+1)*2^i < M^power L)))

theorem budgetEv {i : Fin (D L+2)} {k : E} (hk : Holds x k i.val) (M : ℕ) (r : List Bool) :
    Straight.test x r (budget L M k) = true ↔ (D L+1)*2^i.val < M^power L := by
  rw [budget,everyEv,List.all_eq_true]
  simp only [List.mem_range,testOr,testNeg,testEq,hk r,evVal,testVal,Bool.or_eq_true,
    Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
  exact ⟨fun g => (g i i.isLt).resolve_left (by simp),fun g m _ =>
    or_iff_not_imp_left.mpr fun e => (not_not.mp e : i.val = m) ▸ g⟩

def checker (L n w M : ℕ) (f : Check L) (a b c : V) :=
  let d := D L
  let k := number (shift a 1) (d+2) (d+2)
  let i := number (shift c (n+1)) (d+1) (d+1)
  let t := shift (shift c (n+1)) (d+1)
  let j := number t (power L) (power L)
  let u := long n (shift t (power L))
  let s := key d (offset (shift (shift a 1) (d+2)) i (d+d+(d+1)))
  let row := d+power L*w
  let l := shift b (L+w)
  let y := offset (shift l row) i row
  let z := refs l d
  let z' := refs y d
  E.mux (.port a.p a.base)
    (both (budget L M k)
      (either (neg (component L w f l j u))
        (either (neg (component L w f y j u))
          (either (same z z') (neg (cutEq k (hashBit s z) (hashBit s z')))))))
    (neg (f (refs b L) (shift b L) (long n c)))

theorem boolNot (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

theorem checkerEv {w : Encoding.Layout W} {f : Check L} {R : Vec L → W → Addr n → Prop}
    (hf : Correct x n w f R) {a b c : V} {u : First L} {v : Challenge L W} {z : Reply L (Addr n)}
    (hu : Has x a (first L) u) (hv : Has x b (challenge L w) v)
    (hz : Has x c (reply L (Encoding.addr n)) z) (M : ℕ) (r : List Bool) :
    Straight.test x r (checker L n w.width M f a b c) = true ↔ Prenex.test R M u v z := by
  have hk := num (fst (snd hu))
  have hi := num (fst (snd hz))
  have hj := num (fst (snd (snd hz)))
  have ha := num (snd (snd (snd hz)))
  have h0 := hf (vec (fst (fst hv))) (snd (fst hv)) (num (fst hz)) r
  have hs := keySpec (sub (snd (snd hu)) hi)
  have hl := fst (snd hv)
  have hy := sub (snd (snd hv)) hi
  have el := compEv hf hl hj ha r
  have ey := compEv hf hy hj ha r
  have sameRow := sameEv (vec (fst hl)) (vec (fst hy)) r
  have cutRow := cutEv hk (show u.2.1.val ≤ D L+1 from Nat.le_of_lt_succ u.2.1.isLt)
    (a := output (u.2.2 z.2.1) v.2.1.1) (b := output (u.2.2 z.2.1) (v.2.2 z.2.1).1)
    (f := hashBit (key (D L) _) (refs _ (D L)))
    (g := hashBit (key (D L) _) (refs _ (D L)))
    (hashEv (vec (fst hl)) hs) (hashEv (vec (fst hy)) hs) r
  unfold checker Prenex.test
  rw [testMux,bit (fst hu) r]
  split
  · simp only [testAnd,testOr,testNeg,Bool.and_eq_true,Bool.or_eq_true,boolNot]
    exact and_congr (budgetEv hk M r) (or_congr (not_congr el)
      (or_congr (not_congr ey) (or_congr sameRow (not_congr cutRow))))
  · rw [testNeg,boolNot]
    exact not_congr h0
end Median.CoverCode
