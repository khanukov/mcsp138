import Median.Queries
open Finset
namespace Median.Circuit
open Hash Oracle
open scoped Classical
noncomputable section
variable (n s : Nat)

def unpack (w : Word) : Code n s := fun i => if w.getD i.val false then 1 else 0

theorem roundTrip (x : Code n s) : unpack n s (word x) = x := by
  funext i
  simp [unpack,word,List.getD,List.getElem?_eq_getElem,i.isLt]
  exact (show ∀ z : Bit, (if z = 1 then (1:Bit) else 0) = z by decide) _

def nonemptyQ (st : State n s) := ∃ x, ∀ u, ok n s st x u = true

theorem nonemptySpec (st : State n s) : nonemptyQ n s st ↔ (space n s st).Nonempty := by
  simp only [nonemptyQ,Finset.Nonempty,space,viableMem]

def startPos (st : State n s) : Nat := match st with
| none => 0
| some (_,i,_) => i+1

def invariant (t : Table) (st : State n s) :=
  ∀ x, x ∈ space n s st ↔ valid n s x = true ∧ Agree (table n s x) t (startPos n s st)

theorem base (t : Table) : invariant n s t none := by
  intro x
  change x ∈ initial n s ↔ _
  rw [initialMem]
  simp [Agree,startPos]

def miss (t : Table) (st : State n s) (x : Code n s) (i : Nat) :=
  startPos n s st ≤ i ∧ i < 2^n ∧ table n s x i ≠ t i

theorem suffix (t : Table) (st : State n s) (inv : invariant n s t st)
    (x : Code n s) (m : x ∈ space n s st) :
    miss n s t st x = (fun i => i < 2^n ∧ table n s x i ≠ t i) := by
  funext i
  apply propext
  exact ⟨fun a => a.2,fun a => ⟨Nat.le_of_not_lt fun h => a.2 (((inv x).mp m).2 i h),a⟩⟩

abbrev Result := Option (Option (Code n s))
variable {I : Type}
def machine (q : State n s → I → Option Word × Nat) (t : Table) (st : State n s) :
    List I → Result n s × Nat
| [] => (if nonemptyQ n s st then none else some none,1)
| r::rs =>
  if nonemptyQ n s st then
    let a := q st r
    let b := match a.1 with
    | none => machine q t st rs
    | some w =>
      let x := unpack n s w
      if e : ∃ i, miss n s t st x i then
        machine q t (some (x,Nat.find e,t (Nat.find e))) rs
      else (some (some x),0)
    (b.1,1+a.2+b.2)
  else (some none,1)

theorem simulate (q : State n s → I → Option Word × Nat)
    (sel : Space (size n s) → I → Option (Code n s))
    (refines : ∀ st r, (space n s st).Nonempty →
      (q st r).1 = (sel (space n s st) r).map word)
    (validSel : ∀ v r x, sel v r = some x → x ∈ v)
    (t : Table) (st : State n s) (inv : invariant n s t st) (rs : List I) :
    (machine n s q t st rs).1 = drive sel (table n s) t (2^n) (space n s st) rs := by
  classical
  induction rs generalizing st with
  | nil => simp only [machine,drive,nonemptySpec]
  | cons r rs ih =>
    rw [machine,drive]
    by_cases p : (space n s st).Nonempty
    · simp only [if_pos ((nonemptySpec _ _ _).mpr p),if_pos p,refines st r p]
      cases a : sel (space n s st) r with
      | none => exact ih _ inv
      | some x =>
        have m := validSel _ _ _ a
        simp only [Option.map,roundTrip,suffix n s t st inv x m]
        by_cases e : ∃ i < 2^n, table n s x i ≠ t i
        · have h : ¬Agree (table n s x) t (2^n) := fun g =>
            (Nat.find_spec e).2 (g _ (Nat.find_spec e).1)
          have eq := restore n s _ t _ inv x m e
          simp only [dif_pos e,if_neg h,eq]
          have first : Agree (table n s x) t (Nat.find e) :=
            fun i hi => Classical.byContradiction fun d => Nat.find_min e hi ⟨by have := Nat.find_spec e; omega,d⟩
          exact ih _ (fun y => rebuild n s x t _ (Nat.find_spec e).1 first y)
        have g : Agree (table n s x) t (2^n) :=
          fun i hi => Classical.byContradiction fun d => e ⟨i,hi,d⟩
        simp [e,g]
    simp [nonemptySpec,p]

def det (st : State n s) (_ : Unit) := (some (rebuildD n s st).1,(rebuildD n s st).2)

theorem detCorrect (t : Table) :
    let r := machine n s (det n s) t none (List.replicate (3*size n s+1) ())
    r.1 ≠ none ∧ correct n s t r.1 := by
  have a := simulate n s (det n s) (fun v _ => chooseD v (table n s))
  have b : ∀ st r, (space n s st).Nonempty →
      (det n s st r).1 = (chooseD (space n s st) (table n s)).map word := by
    intro st _ p
    obtain ⟨x,_,m,e⟩ := (rebuildDSpec n s st p).1
    simp [m,e,det]
  have c : ∀ v (_ : Unit) x, chooseD v (table n s) = some x → x ∈ v := by
    intro v _ x e
    unfold chooseD at e
    split at e
    next p =>
      have z := (Classical.choose_spec (deterministic v (table n s) p).1).1
      exact (Option.some.inj e) ▸ (mem_sdiff.mp z).1
    contradiction
  simp only [a b c t none (base n s t)]
  exact searchMCSP n s t

theorem randRefines (t : Table) (ss : List (Coins n s)) :
    (machine n s (rebuildR n s) t none ss).1 =
    drive chooseR (table n s) t (2^n) (initial n s) ss :=
  simulate n s _ _ (fun st r p => (rebuildRSpec _ _ st r p).1) chosenR t _ (base n s t) ss

theorem randCorrect (t : Table) (ss : List (Coins n s)) :
    correct n s t (machine n s (rebuildR n s) t none ss).1 := by
  rw [randRefines]
  exact zeroError n s t ss
end
end Median.Circuit
