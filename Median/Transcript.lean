import Median.Resources
import Median.Executable
namespace Median.Transcript
open Circuit Oracle Input Executable Fixed Reduction Wire Hash
variable {n s : ℕ} {A I : Type}

-- Instrumentation only. These lists are never stored by the streaming program.
def Small (B : ℕ) (l : List Word) := ∀ w ∈ l, w.length ≤ B
def volume (l : List Word) := (l.map List.length).sum

theorem volumeLe {B l} (h : Small B l) : volume l ≤ l.length * B := by
  induction l with
  | nil => simp [volume]
  | cons w l ih =>
    have a := h w (by simp)
    have b := ih (fun u hu => h u (by simp [hu]))
    change w.length + volume l ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem join {B a b} (u : Small B a) (v : Small B b) : Small B (a ++ b) := by
  intro i p
  exact (List.mem_append.mp p).elim (u i) (v i)

def record (q : Box) (send : I → Request n s) (read : I → Bool → Bool) :
    Program I A → A × List Word
| .done a => (a,[])
| .ask i next =>
  let w := write (emit (send i))
  let z := record q send read (next (read i (q w)))
  (z.1,w::z.2)

theorem recordSpec (q : Box) (send : I → Request n s) (read : I → Bool → Bool)
    (pos : ∀ i, startPos n s (Size.state (send i)) ≤ 2^n) (p : Program I A) :
    ((record q send read p).1,(record q send read p).2.length) =
      Oracle.run (fun i => read i (call n s q (send i))) p ∧
      Small (Size.total n s) (record q send read p).2 := by
  induction p with
  | done => exact ⟨rfl,by simp [Small,record]⟩
  | ask i next ih =>
    have u := ih (read i (call n s q (send i)))
    simp only [record,Oracle.run,call] at u ⊢
    refine ⟨?_,?_⟩
    · obtain ⟨a,b⟩ := Prod.mk.inj (u.1.trans Prod.mk.eta.symm)
      simp [a,b]
    intro w h
    rcases List.mem_cons.mp h with rfl|h
    · exact Size.queryLength _ (pos i)
    exact u.2 w h

def keep {α} (_ : α) (b : Bool) := b
def billD (q : Box) (st : State n s) (_ : Unit) : List Word :=
  let L := size n s
  let a := record q (.countBelow st ·) keep (bisect 1 (2^L+1) L)
  let b := record q (.select st a.1 ·) keep (recover [] L)
  a.2 ++ b.2

def probe (st : State n s) (r : Coins n s) (i : ℕ) : Request n s :=
  .extend st r ⟨i % (size n s+2),Nat.mod_lt _ (by omega)⟩ []
def invert (k i : ℕ) (b : Bool) := if i < k then !b else true

def billR (q : Box) (st : State n s) (r : Coins n s) : List Word :=
  let L := size n s
  let a := record q (probe st r) (invert (L+2)) (bisect 0 (L+2) (L+1))
  let j : depth n s := ⟨a.1%(L+2),Nat.mod_lt _ (by omega)⟩
  let p := write (emit (.collision st r j))
  a.2 ++ p :: (if q p then [] else
    (record q (.extend st r j ·) keep (recover [] L)).2)

def Accounts (q : Box) (sel : State n s → I → Option Word × ℕ)
    (bill : Box → State n s → I → List Word) :=
  ∀ st r, startPos n s st ≤ 2^n →
    (bill q st r).length = (sel st r).2 ∧ Small (Size.total n s) (bill q st r)

theorem billDSpec (n s : ℕ) (q : Box) :
    Accounts q (Executable.chooseD n s q) billD := by
  intro st r h
  let L := size n s
  have a := recordSpec q (fun i => Request.countBelow st i) keep (fun _ => h) (bisect 1 (2^L+1) L)
  let u := (record q (fun i => Request.countBelow st i) keep (bisect 1 (2^L+1) L)).1
  have b := recordSpec q (fun p => Request.select st u p) keep (fun _ => h) (recover [] L)
  refine ⟨?_,join a.2 b.2⟩
  have x := congrArg Prod.fst a.1
  have y := congrArg Prod.snd a.1
  have z := congrArg Prod.snd b.1
  simp only [billD,Executable.chooseD,List.length_append]
  simp only [u,L,keep] at x y z
  rw [y,z,x]

theorem billRSpec (n s : ℕ) (q : Box) :
    Accounts q (Executable.chooseR n s q) billR := by
  intro st r h
  let L := size n s
  let k := record q (probe st r) (invert (L+2)) (bisect 0 (L+2) (L+1))
  let j : depth n s := ⟨k.1%(L+2),Nat.mod_lt _ (by omega)⟩
  have a := recordSpec q (probe st r) (invert (L+2)) (fun _ => h) (bisect 0 (L+2) (L+1))
  have b := recordSpec q (fun p => Request.extend st r j p) keep (fun _ => h) (recover [] L)
  have g : (fun i => invert (L+2) i (call n s q (probe st r i))) =
      fun i => if t : i < L+2 then !(call n s q (.extend st r ⟨i,t⟩ [])) else true := by
    funext i
    by_cases t : i < L+2
    · simp [probe,invert,t,show i % (size n s+2) = i from Nat.mod_eq_of_lt t]
    simp [invert,t]
  rw [g] at a
  constructor
  · have x := congrArg Prod.fst a.1
    have y := congrArg Prod.snd a.1
    have z := congrArg Prod.snd b.1
    simp only [billR,Executable.chooseR,List.length_append,List.length_cons]
    simp only [L,keep] at x y z
    simp only [y,← x]
    change _ + ((if call n s q (.collision st r j) then [] else (record q (fun p => Request.extend st r j p) keep (recover [] L)).2).length + 1) = _
    split
    · simp
    · rw [z]
      dsimp only [j,k,L]
      omega
  apply join a.2
  intro w m
  rcases List.mem_cons.mp m with rfl|m
  · exact Size.queryLength (.collision st r j) h
  split at m
  · contradiction
  exact b.2 _ m
end Median.Transcript
