import Median.Wire
namespace Median.Measure
open Wire Straight Ports Parity Gates
def m (e : E) := (code e).length
def R {L} (z : Ref L) (B : ℕ) := ∀ i, m (z i) ≤ B
def Fits (v : V) (B : ℕ) := m v.base ≤ B ∧ (numeral v.p).length ≤ B
theorem mOp (o : Op) (a b : E) :
    m (.op o a b) = (5+idOp o)+m a+m b := by simp [m,code]; omega
theorem mMux (c a b : E) : m (.mux c a b) = 5+m c+m a+m b := by simp [m,code]; omega
theorem mVal (n : ℕ) : m (.val n) = 1+(numeral n).length := by simp [m,code]
theorem mPort (p : ℕ) (i : E) : m (.port p i) = 2+(numeral p).length+m i := by simp [m,code]; omega
theorem mReg (i : E) : m (.reg i) = 3+m i := by simp [m,code]
theorem mClear (e : E) : m (.clear e) = 7+m e := by simp [m,code]
theorem mPush (v k : E) : m (.push v k) = 6+m v+m k := by simp [m,code]; omega
theorem lit (n : ℕ) : m (.val n) ≤ 2*n+2 := by
  rw [mVal]
  have := numLen n n Nat.lt_two_pow_self
  omega
theorem litPow (n : ℕ) : m (.val (2^n)) ≤ 2*n+4 := by
  rw [mVal]
  have p : (0:ℕ) < 2^n := by positivity
  have := numLen (2^n) (n+1) (by rw [pow_succ]; omega)
  omega
theorem litPow' (n : ℕ) : m (.val (2^n+1)) ≤ 2*n+6 := by
  rw [mVal]
  have p : (0:ℕ) < 2^n := by positivity
  have := numLen (2^n+1) (n+2) (by rw [pow_add]; omega)
  omega
theorem mTT (b : Bool) : m (tt b) ≤ 4 := by exact (lit _).trans (by cases b <;> decide)
theorem mZero : m (.val 0) = 2 := by rw [mVal,numeral]; rfl
theorem rFixed {L} (v : Hash.Vec L) : R (fixed v) 4 := by
  intro i
  have u : (v i).val < 2 := ZMod.val_lt _
  exact (lit _).trans (by omega)

theorem fieldM {L B} {z : Ref L} (h : R z B) (p w : ℕ) :
    m (field z p w) ≤ 2+w*(B+18) := by
  induction w with
  | zero => rw [field,mZero]; simp
  | succ w ih =>
    rw [field,mOp,idOp,Nat.succ_mul]
    split
    next t => have := h ⟨p+w,t⟩; omega
    rw [mZero]; omega

theorem everyM {B : ℕ} {l : List ℕ} {f : ℕ → E} (h : ∀ i ∈ l, m (f i) ≤ B) :
    m (every l f) ≤ 4 + l.length*(B+15) := by
  induction l with
  | nil => simp [every]; exact mTT _
  | cons i l ih =>
    have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have := h i (by simp)
    change m (E.op .land (f i) (every l f)) ≤ _
    rw [mOp,idOp,List.length_cons,Nat.succ_mul]; omega

theorem finM {L B} {f : Ref L} (h : R f B) (o : Op) (b : Bool) :
    m ((List.ofFn f).foldr (E.op o) (tt b)) ≤ 4+L*(B+15) := by
  induction L with
  | zero => simp; exact mTT _
  | succ L ih =>
    have a := ih (f := fun i => f i.succ) (fun i => h _)
    have d := h 0
    have : idOp o ≤ 10 := by cases o <;> decide
    rw [List.ofFn_succ,List.foldr_cons,mOp,Nat.succ_mul]
    omega

theorem pushed {B : ℕ} {l : List E} (h : ∀ e ∈ l, m e ≤ B) (k : E) :
    m (pushAll l k) ≤ m k + l.length*(B+6) := by
  induction l with
  | nil => simp [pushAll]
  | cons i l ih =>
    have a := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have := h i (by simp)
    change m (E.push i (pushAll l k)) ≤ _
    rw [mPush,List.length_cons,Nat.succ_mul]; omega

theorem startsM {L B} {z : Ref L} (h : R z B) (p : List Bool) :
    m (starts p (List.ofFn z)) ≤ 4+L*(B+30) := by
  induction p generalizing L with
  | nil => rw [starts]; exact (mTT true).trans (by omega)
  | cons i p ih =>
    cases L with
    | zero => simp [starts]; exact mTT _
    | succ L =>
      have a := ih (z := fun i : Fin L => z i.succ) (fun i => h _)
      have d := h 0
      rw [List.ofFn_succ,starts,both,mOp,idOp,Nat.succ_mul]
      split
      · omega
      rw [neg,mOp,idOp,mZero]; omega

theorem atStart (p : ℕ) (hp : p ≤ 2) : Fits (Ports.start p) 6 := by
  have a := numLen p 2 (by omega)
  exact ⟨mZero.le.trans (by decide),by change (numeral p).length ≤ 6; omega⟩

theorem shifted {v B} (h : Fits v B) (d : ℕ) : Fits (shift v d) (B+2*d+10) := by
  obtain ⟨a,b⟩ := h
  simp only [Fits,shift,mOp,idOp]
  have := lit d
  omega
theorem indexed {v B j J} (h : Fits v B) (g : m j ≤ J) (w : ℕ) :
    Fits (offset v j w) (B+J+2*w+20) := by
  obtain ⟨a,b⟩ := h
  simp only [Fits,offset,mOp,idOp]
  have := lit w
  omega
theorem atRef {v B} (h : Fits v B) (k : ℕ) : R (refs v k) (2*B+2*k+12) := by
  intro i
  rw [refs,mPort,mOp,idOp]
  have := lit i
  obtain ⟨a,b⟩ := h
  omega
theorem atNum {v B k K} (h : Fits v B) (g : m (.val k) ≤ K) (w : ℕ) :
    m (number v k w) ≤ 9+w*(2*B+2*w+12+18)+K := by
  rw [number,mOp,idOp]
  have := fieldM (atRef h w) 0 w
  omega
end Median.Measure
