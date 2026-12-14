import Median.Size

namespace Median.Growth
-- Evaluate the size expressions with a simultaneous monomial majorant.
structure P where
  val : ℕ → ℕ → ℕ
  c : ℕ
  deg : ℕ
  cert : ∀ n s, val n s ≤ c*(n+s+2)^deg

instance (r : ℕ) : OfNat P r where
  ofNat := ⟨fun _ _ => r,r,0,by simp⟩

instance : Add P where
  add f g := ⟨fun n s => f.val n s+g.val n s,f.c+g.c,max f.deg g.deg,by
    intro n s
    rw [add_mul]
    exact Nat.add_le_add
      ((f.cert n s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))))
      ((g.cert n s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))))⟩

instance : Mul P where
  mul f g := ⟨fun n s => f.val n s*g.val n s,f.c*g.c,f.deg+g.deg,by
    intro n s
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul (f.cert n s) (g.cert n s)⟩

def x : P := ⟨fun n _ => n,1,1,by intros; simp; omega⟩
def y : P := ⟨fun _ s => s,1,1,by intros; simp; omega⟩
def word : P := ⟨Circuit.width,1,1,by
  intro n s
  rw [pow_one,one_mul,Circuit.width]
  have := Nat.log2_le_self (n+s+1)
  omega⟩

-- The expressions mirror the bounds in Size and its dependencies. The
-- definitional equality in agrees checks the entire substitution.
abbrev Bill := P → P → P → P
def size (_n s : P) := 2*word + s*(2+2*word)
def power (L : P) := 128*(L+1)
def D (L : P) := power L * L
def F (_n _s B : P) := 2+(word+2)*(B+18)
def row (n s B : P) := 500 + 20*F n s B+10*(n+s)
def checkBill (n s B : P) := 100 + 3*F n s B + 2*(n+s) + s*(row n s B+15)
def simBill (n s B J : P) :=
  50+2*n+J+F n s B + (2+n+s)*(row n s B+J+2*n+30+6)
def allowBill (n s B J : P) :=
  checkBill n s B + 200 + 2*n + J + simBill n s B (2*n+2) + simBill n s B J + simBill n s 4 J
def eqBill (L B K : P) := 4+L*((B+K+15)+15)
def hashBill (L B K : P) := 20+L*((K+B+15)+15)+K
def cutBill (L K F G : P) := 4+(L+1)*((K+2*L+F+G+60)+15)
def budgetBill (L K : P) := 4+(D L+2)*((K+2*D L+60)+15)
def refBill (A k : P) := 2*A+2*k+12
def shiftBill (A d : P) := A+2*d+10
def indexBill (A J w : P) := A+J+2*w+20
def numberBill (A K w : P) := 9+w*(2*A+2*w+12+18)+K
def longBill (n A : P) := numberBill A (2*n+6) (n+1)
def keyBill (A L : P) :=
  refBill A (L+L) + refBill (shiftBill A (L+L)) (L+1)
def componentBill (price : Bill) (L w A J T : P) :=
  price (refBill (indexBill A J L) L) (indexBill (shiftBill A (D L)) J w) T
def coverBill (price : Bill) (L n w A B C : P) :=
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
  200+2*A+budgetBill L k+componentBill price L w l j u+componentBill price L w y j u+
    eqBill d z z'+cutBill d k (hashBill d z s) (hashBill d z' s)+
    price (refBill B L) (shiftBill B L) (longBill n C)
def viabilityBill (n s : P) : Bill := fun B _ J => allowBill n s B J
def sideBill (n s Y : P) : Bill := fun B V J =>
  let I := numberBill V (2*n+4) n
  200+allowBill n s B J+simBill n s B I+simBill n s Y I+J+I+simBill n s B J+simBill n s Y J
def firstW (L : P) := 1 + (D L+2 + (D L+1) * (D L+D L+(D L+1)))
def challengeW (L w : P) :=
  let row := D L + power L * w
  L+w + (row + (D L+1)*row)
def replyW (L u : P) := u + (D L+1 + (power L+u))
def r0 (L : P) := refBill 6 L
def r1 (L : P) := refBill (shiftBill 6 L) L
def initBill (n s : P) := allowBill n s (r0 (size n s)) (longBill n 6)
def prefixBill (L : P) := 4+L*(r0 L+30)
def hitBill (L B : P) := cutBill L (2*(L+1)+2) (hashBill L B 4) 2
def extBill (n s : P) :=
  let L := size n s
  40+hitBill L (r0 L)+prefixBill L+initBill n s
def pairBill (n s : P) :=
  let L := size n s
  100+eqBill L (r0 L) (r1 L)+hitBill L (r0 L)+hitBill L (r1 L)+
    initBill n s+allowBill n s (r1 L) (longBill n 6)
def countBill (n s : P) := 30+coverBill (viabilityBill n s) (size n s) n 0 6 6 6
def selectBill (n s : P) :=
  let L := size n s
  let P := sideBill n s (r0 L)
  let A := shiftBill 6 L
  let B := shiftBill 6 (n+1)
  60+prefixBill L+initBill n s+coverBill P L n n A B 6+
    coverBill P L n n (shiftBill A (firstW L)) (shiftBill B (challengeW L n))
      (shiftBill 6 (replyW L (n+1)))
def total (n s : P) :=
  let L := size n s
  let A := firstW L
  let B := challengeW L n
  let C := replyW L (n+1)
  3+2*L+(n+1)+(A+(challengeW L 0+C))+(L+(A+A)+(n+1+(B+B)+(C+C)))+
    initBill n s+extBill n s+pairBill n s+countBill n s+selectBill n s

set_option maxHeartbeats 6400000 in
theorem agrees (n s : ℕ) : Size.total n s = (total x y).val n s := by rfl

theorem polynomial (n s : ℕ) :
    Size.total n s ≤ (total x y).c*(n+s+2)^(total x y).deg := by
  rw [agrees]
  exact (total x y).cert n s

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem envelope (n s : ℕ) :
    Size.total n s ≤ 157596124348763011*(n+s+2)^16 :=
  polynomial n s

theorem length {n s : ℕ} (r : Reduction.Request n s)
    (pos : Circuit.startPos n s (Size.state r) ≤ 2^n) :
    (Wire.write (Fixed.emit r)).length ≤ 157596124348763011*(n+s+2)^16 :=
  (Size.queryLength r pos).trans (envelope n s)

end Median.Growth
