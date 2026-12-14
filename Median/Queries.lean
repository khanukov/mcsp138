import Median.Circuit
open Finset
namespace Median.Circuit
open Hash Oracle
open scoped Classical
noncomputable section
variable (n s : Nat)
abbrev State := Option (Code n s × Nat × Bool)
abbrev depth := Fin (size n s+2)
abbrev Coins := Seed (size n s)

def hashOK (r : Coins n s) (j : depth n s) (x : Code n s) :=
  cut (show j.val ≤ size n s+1 by omega) r x = 0

def Q2prefix (st : State n s) (r : Coins n s) (j : depth n s) (p : Word) :=
  ∃ x : Code n s, hashOK n s r j x ∧ p <+: word x ∧ ∀ u, ok n s st x u = true
def Q2pair (st : State n s) (r : Coins n s) (j : depth n s) :=
  ∃ x y : Code n s, x ≠ y ∧ hashOK n s r j x ∧ hashOK n s r j y ∧
    ∀ u, ok n s st x u = true ∧ ok n s st y u = true

def space (st : State n s) := viable (ok n s st)

theorem bucketMem (st : State n s) (r : Coins n s) (j : depth n s) (x : Code n s) :
    x ∈ pool (space n s st) r j ↔ hashOK n s r j x ∧ ∀ u, ok n s st x u = true := by
  rw [pool,mem_filter,space,viableMem,hits,mem_filter]
  simp [hashOK,and_comm]

theorem prefixSpec (st : State n s) (r : Coins n s) (j : depth n s) (p : Word) :
    Q2prefix n s st r j p ↔ Feasible (codes (fun x => x ∈ pool (space n s st) r j)) p := by
  constructor
  · rintro ⟨x,a,⟨z,e⟩,b⟩
    exact ⟨z,x,(bucketMem _ _ _ _ _ _).mpr ⟨a,b⟩,e.symm⟩
  rintro ⟨z,x,m,e⟩
  obtain ⟨a,b⟩ := (bucketMem _ _ _ _ _ _).mp m
  exact ⟨x,a,⟨z,e.symm⟩,b⟩

theorem pairSpec (st : State n s) (r : Coins n s) (j : depth n s) :
    Q2pair n s st r j ↔ duplicate (pool (space n s st) r j) := by
  simp only [Q2pair,duplicate,bucketMem]
  constructor
  · rintro ⟨x,y,d,a,b,h⟩
    exact ⟨x,⟨a,fun u => (h u).1⟩,y,⟨b,fun u => (h u).2⟩,d⟩
  rintro ⟨x,⟨a,h⟩,y,⟨b,g⟩,d⟩
  exact ⟨x,y,d,a,b,fun u => ⟨h u,g u⟩⟩

theorem depthSpec (st : State n s) (r : Coins n s) (j : depth n s) :
    Q2prefix n s st r j [] ↔ emptyAt (space n s st) r j = false := by
  rw [prefixSpec,emptyAtSpec]
  constructor
  · rintro ⟨_,x,m,_⟩
    exact ⟨x,m⟩
  rintro ⟨x,m⟩
  exact ⟨word x,x,m,rfl⟩

def Q3size (st : State n s) (m : Nat) :=
  2^size n s < m ∨ levelThree (fun x (_ : Unit) u => ok n s st x u = true) m
def Q3prefix (st : State n s) (U : Nat) (p : Word) :=
  ∃ x : Code n s, p <+: word x ∧ candidate (ok n s st) (table n s) U x

theorem sizeSpec (st : State n s) (m : Nat) :
    Q3size n s st m ↔ answer (space n s st) m = true := by
  unfold Q3size answer space viable
  rw [levelSpec,decide_eq_true_eq]

theorem selectSpec (st : State n s) (U : Nat) (p : Word) :
    Q3prefix n s st U p ↔
    askPrefix (passing (space n s st) (table n s) U) p = true := by
  unfold Q3prefix askPrefix space
  rw [decide_eq_true_eq]
  simp_rw [candidateSpec _ _ (padded n s)]
  constructor
  · rintro ⟨x,⟨z,e⟩,m⟩
    exact ⟨z,x,m,e.symm⟩
  rintro ⟨z,x,m,e⟩
  exact ⟨x,⟨z,e.symm⟩,m⟩

def rebuildD (st : State n s) :=
  let a := run (fun m => decide (Q3size n s st m)) (bisect 1 (2^size n s+1) (size n s))
  let b := run (fun p => decide (Q3prefix n s st a.1 p)) (recover [] (size n s))
  (b.1,a.2+b.2)

theorem rebuildDSpec (st : State n s) (p : (space n s st).Nonempty) :
    (∃ x ∈ center (space n s st) (table n s), chooseD (space n s st) (table n s) = some x ∧
      word x = (rebuildD n s st).1) ∧ (rebuildD n s st).2 = 2*size n s := by
  have a : (fun m => decide (Q3size n s st m)) = answer (space n s st) := by
    funext m
    simp [sizeSpec]
  have b (U) : (fun p => decide (Q3prefix n s st U p)) =
      askPrefix (passing (space n s st) (table n s) U) := by
    funext z
    simp [selectSpec]
  unfold rebuildD
  simp only [a,b]
  have d := deterministic _ (table n s) p
  have e := Classical.choose_spec d.1
  exact ⟨⟨_,e.1,dif_pos p,e.2⟩,d.2⟩

def emptyQuery (st : State n s) (r : Coins n s) (i : Nat) :=
  if h : i < size n s+2 then !(decide (Q2prefix n s st r ⟨i,h⟩ [])) else true

def rebuildR (st : State n s) (r : Coins n s) :=
  let a := run (emptyQuery n s st r) (bisect 0 (size n s+2) (size n s+1))
  let j : depth n s := ⟨a.1 % (size n s+2),Nat.mod_lt _ (by omega)⟩
  if Q2pair n s st r j then (none,a.2+1) else
    let b := run (fun p => decide (Q2prefix n s st r j p)) (recover [] (size n s))
    (some b.1,a.2+1+b.2)

theorem rebuildRSpec (st : State n s) (r : Coins n s) (p : (space n s st).Nonempty) :
    (rebuildR n s st r).1 = (chooseR (space n s st) r).map word ∧
    (rebuildR n s st r).2 ≤ 2*size n s+2 := by
  classical
  let V := space n s st
  have a : emptyQuery n s st r = emptyAt V r := by
    funext i
    by_cases e : i < size n s+2
    · rw [emptyQuery,dif_pos e]
      have eq := depthSpec n s st r ⟨i,e⟩
      change Q2prefix _ _ _ _ _ _ ↔ emptyAt V r i = false at eq
      simp [eq]
    simp [emptyQuery,emptyAt,e]
  let j := deepest V r
  have z := deepestSearch V p r
  have m : (pool V r j).Nonempty := by
    obtain ⟨x,hx⟩ := p
    have h : (pool V r 0).Nonempty :=
      ⟨x,mem_filter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,funext fun i => Fin.elim0 i⟩⟩⟩
    let D := univ.filter fun i => (pool V r i).Nonempty
    have hD : D.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have eq : j = D.max' hD := by
      apply le_antisymm
      · unfold j deepest; apply Finset.sup_le; exact fun i hi => D.le_max' i hi
      · exact le_sup (f := id) (D.max'_mem _)
    rw [eq]
    exact (mem_filter.mp (D.max'_mem _)).2
  have eqj : (⟨j.val % (size n s+2),Nat.mod_lt _ (by omega)⟩ : depth n s) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have ans : (fun p => decide (Q2prefix n s st r j p)) =
      askPrefix (fun y => y ∈ pool V r j) := by
    funext u
    simp [askPrefix,prefixSpec,V]
  have unique : ¬ Q2pair n s st r j ↔ ∃ x, pool V r j = {x} :=
    (not_congr (pairSpec n s st r j)).trans (uniqueBucket _ m)
  unfold rebuildR
  simp only [a,z.1,z.2,show deepest V r = j from rfl,eqj]
  change _ = (chooseR V r).map word ∧ _
  unfold chooseR
  simp only [show deepest V r = j from rfl]
  by_cases e : Q2pair n s st r j
  · have no := mt unique.mpr (not_not.mpr e)
    simp only [if_pos e,dif_neg no,Option.map_none]
    exact ⟨rfl,by omega⟩
  have yes := unique.mp e
  have recov := randomRecovery V r yes.choose yes.choose_spec
  simp only [if_neg e,dif_pos yes,ans,Option.map_some]
  exact ⟨congrArg some recov.1,by
    change size n s+1+1+(pick (fun y => y ∈ pool V r j)).2 ≤ _
    rw [recov.2]; omega⟩
end
end Median.Circuit
