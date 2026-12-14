import Median.Bounds
namespace Median.Circuit
open Hash
open scoped Classical

-- Each recursion reads exactly the current address. No suffix is inspected on failure.
def scan (a b : Table) (start : Nat) : Nat → Option Nat
| 0 => none
| j+1 => if a start = b start then scan a b (start+1) j else some start

theorem scanNone (a b : Table) (i j : Nat) :
    scan a b i j = none ↔ ∀ z, i ≤ z → z < i+j → a z = b z := by
  induction j generalizing i with
  | zero => simp [scan]; omega
  | succ j ih =>
    rw [scan]
    split
    next h =>
      rw [ih]
      constructor
      · intro p z l r
        by_cases e : z = i
        · exact e ▸ h
        exact p z (by omega) (by omega)
      exact fun p z l r => p z (by omega) (by omega)
    next h =>
      exact ⟨by simp,fun p => False.elim (h (p i le_rfl (by omega)))⟩

theorem scanFirst (a b : Table) (i j k : Nat) (l : i ≤ k) (r : k < i+j)
    (earlier : ∀ z, i ≤ z → z < k → a z = b z) (d : a k ≠ b k) :
    scan a b i j = some k := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [scan]
    by_cases e : i = k
    · subst i; simp [d]
    rw [if_pos (earlier i le_rfl (by omega))]
    exact ih _ (by omega) (by omega) (fun z g => earlier z (by omega))

theorem scanRefines (n s : Nat) (st : State n s) (x : Code n s) (t : Table) :
    scan (table n s x) t (startPos n s st) (2^n-startPos n s st) =
      if e : ∃ i, miss n s t st x i then some (Nat.find e) else none := by
  classical
  split
  next e =>
    obtain ⟨a,b,c⟩ := Nat.find_spec e
    exact scanFirst _ _ _ _ _ a (by omega) (fun z g h =>
      Classical.byContradiction fun bad => Nat.find_min e h ⟨g,by omega,bad⟩) c
  next e =>
    rw [scanNone]
    exact fun z a b => Classical.byContradiction fun bad => e ⟨z,a,by omega,bad⟩

-- The new address is strictly after the inspected error, even if it was the last bit.
theorem progress (n s : Nat) (t : Table) (st : State n s) (x : Code n s)
    (e : ∃ i, miss n s t st x i) :
    let next := startPos n s (some (x,Nat.find e,t (Nat.find e)))
    startPos n s st < next ∧ next ≤ 2^n := by
  obtain ⟨a,b,_⟩ := Nat.find_spec e
  exact ⟨Nat.lt_succ_of_le a,b⟩
end Median.Circuit
