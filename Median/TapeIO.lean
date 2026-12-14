import Median.Traffic

namespace Median.TapeIO
open scoped Classical
open Oracle Executable Transcript Traffic Circuit Hash
-- Left of the head is a dense stack of written bits, nearest first.
-- All cells strictly to the right are blank. Reject invalid transitions.
-- The guard k allows cells 0,...,k including the blank end cell.
structure Tape where
  left : Word
  head : Option Bool
  answers : Word -- reverse log for analysis only

inductive Action where
  | put (b : Bool)
  | ask
  | back
  | erase

def step (q : Box) (k : ℕ) : Action → Tape → Option Tape
| .put b, ⟨l,none,r⟩ => if l.length < k then some ⟨b::l,none,r⟩ else none
| .ask, ⟨l,none,r⟩ => some ⟨l,none,q l.reverse :: r⟩
| .back, ⟨b::l,none,r⟩ => some ⟨l,some b,r⟩
| .erase, ⟨l,some _,r⟩ => some ⟨l,none,r⟩
| _,_ => none

def run (q : Box) (k : ℕ) : List Action → Tape → Option Tape
| [],t => some t
| a::as,t => (step q k a t).bind (run q k as)

def wipe : ℕ → List Action
| 0 => []
| j+1 => .back :: .erase :: wipe j

def transmit (w : Word) := w.map Action.put ++ .ask :: wipe w.length
def script (l : List Word) := l.flatMap transmit
variable (q : Box) (k : ℕ)

theorem cleared (l r : Word) (a : List Action) :
    run q k (wipe l.length ++ a) ⟨l,none,r⟩ = run q k a ⟨[],none,r⟩ := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem written (w l r : Word) (a : List Action) (h : w.length+l.length ≤ k) :
    run q k (w.map Action.put ++ a) ⟨l,none,r⟩ =
      run q k a ⟨w.reverse ++ l,none,r⟩ := by
  induction w generalizing l with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons] at h
    have u : l.length < k := by omega
    simp only [List.map_cons,List.cons_append,run,step,if_pos u,Option.bind_some,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _ (by rw [List.length_cons]; omega)

theorem delivered (w r : Word) (a : List Action) (h : w.length ≤ k) :
    run q k (transmit w ++ a) ⟨[],none,r⟩ =
      run q k a ⟨[],none,q w :: r⟩ := by
  rw [transmit,List.append_assoc,written _ _ _ _ _ _ (by simpa using h),List.append_nil,
    List.cons_append,run,step,List.reverse_reverse,Option.some_bind]
  simpa using cleared q k w.reverse (q w :: r) a

theorem replay (l : List Word) (r : Word) (h : Transcript.Small k l) :
    run q k (script l) ⟨[],none,r⟩ = some ⟨[],none,(l.map q).reverse ++ r⟩ := by
  induction l generalizing r with
  | nil => rfl
  | cons w l ih =>
    change run q k (transmit w ++ script l) _ = _
    rw [delivered q k w r _ (h w (by simp)),ih _ (fun v hv => h _ (by simp [hv]))]
    simp

theorem wipeCost (j : ℕ) : (wipe j).length = 2*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [wipe,ih]; omega

theorem cycles (l : List Word) : (script l).length = 3*volume l + l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change (transmit w ++ script l).length = _
    rw [List.length_append,ih]
    simp only [transmit,List.length_append,List.length_map,List.length_cons,wipeCost,
      volume,List.map_cons,List.sum_cons]
    omega

theorem cyclesLe {l : List Word} (h : Transcript.Small k l) :
    (script l).length ≤ (3*k+1)*l.length := by
  rw [cycles,add_mul,one_mul,mul_assoc,mul_comm k]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (volumeLe h)) _

-- Each call can be implemented independently, returning exactly one bit.
def channel (q : Box) (w : Word) : Bool :=
  match run q w.length (transmit w) ⟨[],none,[]⟩ with
  | some ⟨[],none,[b]⟩ => b
  | _ => false

theorem faithful : channel q = q := by
  funext w
  have h := delivered q w.length w [] [] le_rfl
  rw [List.append_nil] at h
  simp [channel,h,run]

theorem detIO (n s : ℕ) (xs : Word) (len : xs.length = 2^n) :
    let l := detLog n s box3 xs
    let Q := Size.total n s
    run box3 Q (script l) ⟨[],none,[]⟩ = some ⟨[],none,(l.map box3).reverse⟩ ∧
    (script l).length ≤ (3*Q+1)*((2*size n s+1)*(3*size n s+1)+1) := by
  let rs := List.replicate (3*size n s+1) ()
  let t := fun j => xs.getD j false
  have p (st) : feasible n s box3 st = true ↔ nonemptyQ n s st := by
    simp [feasible,call3,Reduction.answer]
  have h := bounded (billDSpec n s box3) none xs rs (Nat.zero_le _)
  refine ⟨by simpa using replay _ _ _ [] h, (cyclesLe _ h).trans ?_⟩
  rw [count (billDSpec n s box3) p t _ _ _ (by simp [startPos,len])
    (fun i _ => by simp [startPos,t]),chooseDSpec]
  exact Nat.mul_le_mul_left _ (mainDet n s t).2.2

theorem randIO (n s : ℕ) (xs : Word) (rs : List (Coins n s)) :
    let l := randLog n s box2 xs rs
    let Q := Size.total n s
    run box2 Q (script l) ⟨[],none,[]⟩ = some ⟨[],none,(l.map box2).reverse⟩ ∧
    (script l).length ≤ (3*Q+1)*l.length := by
  have h := bounded (billRSpec n s box2) none xs rs (Nat.zero_le _)
  exact ⟨by simpa using replay _ _ _ [] h,cyclesLe _ h⟩

theorem randCycles (n s : ℕ) (xs : Word) (len : xs.length = 2^n) (j : ℕ) :
    3*(∑ u : Fin j → Coins n s, (script (randLog n s box2 xs (List.ofFn u))).length) ≤
      (3*Size.total n s+1)*(((2*size n s+3)*(32*(3*size n s+1))+3)*tapes (size n s) j) := by
  let t := fun i => xs.getD i false
  have p (st) : feasible n s box2 st = true ↔ nonemptyQ n s st := by
    rw [feasible,call2 _ _ _ rfl,decide_eq_true_eq]
    rfl
  have b (rs : List (Coins n s)) :
      (script (randLog n s box2 xs rs)).length ≤
      (3*Size.total n s+1)*(machine n s (rebuildR n s) t none rs).2 := by
    apply (randIO n s xs rs).2.trans
    unfold randLog
    rw [count (billRSpec n s box2) p t _ _ _ (by simp [startPos,len])
        (fun i _ => by simp [startPos,t]),chooseRSpec]
  apply (Nat.mul_le_mul_left 3 (Finset.sum_le_sum (s := Finset.univ)
    (fun u : Fin j → Coins n s => fun _ => b (List.ofFn u)))).trans
  rw [← Finset.mul_sum,mul_left_comm]
  exact Nat.mul_le_mul_left _ (totalExpectedCalls n s t j)

end Median.TapeIO
