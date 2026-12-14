import Median.Search
import Median.Stopping
open Finset
namespace Median.Hash
open scoped Classical
open Oracle
noncomputable section
variable {L : Nat}

def emptyAt (v : Space L) (s : Seed L) (j : Nat) : Bool :=
  if hj : j < L+2 then decide (¬ (pool v s ⟨j,hj⟩).Nonempty) else true

theorem emptyAtSpec (v : Space L) (s : Seed L) (i : Fin (L+2)) :
    emptyAt v s i = false ↔ (pool v s i).Nonempty := by simp [emptyAt,nonempty_iff_ne_empty]

theorem deepestSearch (v : Space L) (p : v.Nonempty) (s : Seed L) :
    let r := run (emptyAt v s) (bisect 0 (L+2) (L+1))
    r.1 = (deepest v s).val ∧ r.2 = L+1 := by
  have lo : emptyAt v s 0 = false := by
    obtain ⟨x,hx⟩ := p
    apply (emptyAtSpec v s 0).mpr
    exact ⟨x,mem_filter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,funext fun i => Fin.elim0 i⟩⟩⟩
  have hi : emptyAt v s (L+2) = true := by simp [emptyAt]
  have b : L+2 ≤ 2^(L+1) := Nat.lt_two_pow_self
  let r := run (emptyAt v s) (bisect 0 (L+2) (L+1))
  obtain ⟨_,u,a,c,d⟩ := adjacent (emptyAt v s) 0 (L+2) (L+1) (by omega) (by omega) lo hi
  change r.1 < L+2 at u
  change emptyAt v s r.1 = false at a
  change emptyAt v s (r.1+1) = true at c
  refine ⟨?_,d⟩
  change r.1 = (deepest v s).val
  let i : Fin (L+2) := ⟨r.1,u⟩
  suffices i = deepest v s from congrArg Fin.val this
  unfold deepest
  apply le_antisymm
  · exact le_sup (f := id) (mem_filter.mpr ⟨mem_univ i,(emptyAtSpec v s i).mp a⟩)
  apply Finset.sup_le
  intro j hj
  change j ≤ i
  by_contra! lt
  have l : r.1+1 ≤ j.val := Nat.succ_le_of_lt lt
  let k : Fin (L+2) := ⟨r.1+1,by omega⟩
  obtain ⟨x,hx⟩ := (mem_filter.mp hj).2
  obtain ⟨m,h⟩ := mem_filter.mp hx
  have e : emptyAt v s (r.1+1) = false := (emptyAtSpec v s k).mpr
    ⟨x,mem_filter.mpr ⟨m,nested _ _ l x h⟩⟩
  simp [e] at c

def duplicate (v : Space L) := ∃ x ∈ v, ∃ y ∈ v, x ≠ y

theorem uniqueBucket (v : Space L) (p : v.Nonempty) :
    ¬duplicate v ↔ ∃ x, v = {x} := by
  obtain ⟨x,hx⟩ := p
  constructor
  · intro h
    refine ⟨x,?_⟩
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => Classical.byContradiction fun e => h ⟨y,hy,x,hx,e⟩,fun e => e.symm ▸ hx⟩
  rintro ⟨z,rfl⟩
  simp [duplicate]

theorem randomRecovery (v : Space L) (s : Seed L) (x : Vec L)
    (e : pool v s (deepest v s) = {x}) :
    let r := pick (fun y => y ∈ pool v s (deepest v s))
    r.1 = word x ∧ r.2 = L := by
  obtain ⟨⟨y,m,w⟩,d⟩ := pickSpec (fun y => y ∈ pool v s (deepest v s)) ⟨x,by simp [e]⟩
  have a := mem_singleton.mp (e ▸ m : y ∈ ({x} : Space L))
  exact ⟨w.symm.trans (congrArg word a),d⟩

-- Compact predicates for the viable set and both orientations.
def viable {N : Nat} (ok : Vec L → Fin (N+1) → Bool) :=
  domain (fun x (_ : Unit) u => ok x u = true)

theorem viableMem {N : Nat} (ok : Vec L → Fin (N+1) → Bool) (x : Vec L) :
    x ∈ viable ok ↔ ∀ u, ok x u = true := by simp [viable,domainMem]

theorem boundedSide {N : Nat} (ok : Vec L → Fin (N+1) → Bool)
    (f : Vec L → Table) (pad : ∀ x j, N ≤ j → f x j = false)
    (x : Vec L) (b : Bool) :
    domain (compareRow ok f x b) = side (viable ok) (if b then low f else high f) x := by
  ext y
  rw [compareSpec,side,mem_filter,viableMem]
  apply and_congr_right
  intro _
  cases b
  · change (∃ i < N, Agree (f y) (f x) i ∧ f y i = true ∧ f x i = false) ↔ Before (f x) (f y)
    constructor
    · rintro ⟨i,_,g,a,c⟩
      exact ⟨i,fun j h => (g j h).symm,c,a⟩
    rintro ⟨i,g,a,c⟩
    have lt : i < N := by
      by_contra! h
      simp [pad y i h] at c
    exact ⟨i,lt,fun j h => (g j h).symm,c,a⟩
  · change (∃ i < N, Agree (f y) (f x) i ∧ f y i = false ∧ f x i = true) ↔ Before (f y) (f x)
    constructor
    · rintro ⟨i,_,g,a,c⟩
      exact ⟨i,g,a,c⟩
    rintro ⟨i,g,a,c⟩
    have lt : i < N := by
      by_contra! h
      simp [pad x i h] at c
    exact ⟨i,lt,g,a,c⟩

def candidate {N : Nat} (ok : Vec L → Fin (N+1) → Bool)
    (f : Vec L → Table) (U : Nat) (x : Vec L) :=
  (∀ u, ok x u = true) ∧ levelThree (compareRow ok f x true) ((2*U+2)/3) ∧
    levelThree (compareRow ok f x false) ((2*U+2)/3)

theorem candidateSpec {N : Nat} (ok : Vec L → Fin (N+1) → Bool)
    (f : Vec L → Table) (pad : ∀ x j, N ≤ j → f x j = false) (U : Nat) :
    candidate ok f U = passing (viable ok) f U := by
  funext x
  apply propext
  unfold candidate passing
  simp_rw [levelSpec,boundedSide ok f pad,viableMem]
  simp
end
end Median.Hash
