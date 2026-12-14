import Median.Main

namespace Median.Input
open Circuit Hash Oracle
open scoped Classical
noncomputable section
variable {α : Type}

-- Stream operations use only the head and remaining suffix. A failed
-- end-of-stream check does not inspect the rest of an overlong input.
def drain : ℕ → List Bool → Bool
| 0, [] => true
| d+1, _::xs => drain d xs
| _, _ => false

theorem drainSpec (d : ℕ) (xs : List Bool) : drain d xs = true ↔ xs.length = d := by
  induction d generalizing xs with
  | zero => cases xs <;> simp [drain]
  | succ d ih => cases xs <;> simp [drain,ih]

def readUntil (predict : Table) (done bad : α) (next : ℕ → Bool → List Bool → α) :
    ℕ → ℕ → List Bool → α
| _, 0, [] => done
| _, 0, _::_ => bad
| _, _+1, [] => bad
| i, d+1, b::xs =>
    if predict i = b then readUntil predict done bad next (i+1) d xs else next i b xs

def aligned (t : Table) (i : ℕ) (xs : List Bool) :=
  ∀ k < xs.length, xs.getD k false = t (i+k)

theorem readSpec (predict t : Table) (done bad : α) (next : ℕ → Bool → List Bool → α)
    (act : ℕ → α) (i d : ℕ) (xs : List Bool) (len : xs.length = d) (a : aligned t i xs)
    (h : ∀ j b ys, j+1+ys.length = i+d → b = t j → aligned t (j+1) ys → next j b ys = act j) :
    readUntil predict done bad next i d xs =
      match scan predict t i d with
      | none => done
      | some j => act j := by
  induction d generalizing i xs with
  | zero =>
    have x : xs = [] := List.length_eq_zero_iff.mp len
    simp [x,readUntil,scan]
  | succ d ih =>
    cases xs with
    | nil => simp at len
    | cons b xs =>
      simp at len
      have e : b = t i := by simpa using a 0 (by simp)
      have p : aligned t (i+1) xs := by
        intro k hk
        simpa [List.getD,Nat.add_assoc,Nat.add_comm 1] using a (k+1) (by simpa using hk)
      subst b
      rw [readUntil,scan]
      split
      · exact ih (i+1) xs len p (fun j b ys l => h j b ys (by omega))
      · exact h i _ xs (by omega) rfl p

theorem readBad (predict : Table) (done bad : α) (next : ℕ → Bool → List Bool → α)
    (i d : ℕ) (xs : List Bool) (len : xs.length ≠ d)
    (h : ∀ j b ys, j < i+d → j+1+ys.length ≠ i+d → next j b ys = bad) :
    readUntil predict done bad next i d xs = bad := by
  induction d generalizing i xs with
  | zero => cases xs <;> simp_all [readUntil]
  | succ d ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp at len
      rw [readUntil]
      split
      · exact ih (i+1) xs len (fun j b ys l u => h j b ys (by omega) (by omega))
      · exact h i b xs (by omega) (by omega)

variable {I : Type} (n s : ℕ)
abbrev Report := Option (Result n s × ℕ)

def finish (st : State n s) (xs : List Bool) (r : Result n s) : Report n s :=
  if drain (2^n-startPos n s st) xs then some (r,1) else none

def online (q : State n s → I → Option Word × ℕ) (st : State n s)
    (xs : List Bool) : List I → Report n s
| [] => finish n s st xs (if nonemptyQ n s st then none else some none)
| r::rs =>
  if nonemptyQ n s st then
    let a := q st r
    let b := match a.1 with
    | none => online q st xs rs
    | some w =>
      let x := unpack n s w
      readUntil (table n s x) (some (some (some x),0)) none
        (fun j bit ys => online q (some (x,j,bit)) ys rs)
        (startPos n s st) (2^n-startPos n s st) xs
    b.map (fun z => (z.1,1+a.2+z.2))
  else finish n s st xs (some none)

theorem wrongLength (q : State n s → I → Option Word × ℕ)
    (st : State n s) (xs : List Bool) (rs : List I)
    (le : startPos n s st ≤ 2^n) (bad : startPos n s st + xs.length ≠ 2^n) :
    online n s q st xs rs = none := by
  induction rs generalizing st xs with
  | nil => simp [online,finish,drainSpec,show xs.length ≠ 2^n-startPos n s st by omega]
  | cons r rs ih =>
    rw [online]
    split
    · cases a : (q st r).1 with
      | none => simp [a,ih st xs le bad]
      | some w =>
        simp only [a]
        rw [readBad]
        · rfl
        · omega
        · intro j b ys l u
          exact ih _ _ (show j+1 ≤ 2^n by omega) (show j+1+ys.length ≠ 2^n by omega)
    · simp [finish,drainSpec,show xs.length ≠ 2^n-startPos n s st by omega]

theorem onlineRefines (q : State n s → I → Option Word × ℕ)
    (t : Table) (st : State n s) (xs : List Bool) (rs : List I)
    (len : startPos n s st + xs.length = 2^n) (a : aligned t (startPos n s st) xs) :
    online n s q st xs rs = some (machine n s q t st rs) := by
  have e : xs.length = 2^n-startPos n s st := by omega
  induction rs generalizing st xs with
  | nil => simp [online,finish,drainSpec,e,machine]
  | cons r rs ih =>
    rw [online,machine]
    split
    · cases h : (q st r).1 with
      | none => simp [h,ih st xs len a e]
      | some w =>
        simp only [h]
        let x := unpack n s w
        rw [readSpec _ t _ _ _ (fun j => some (machine n s q t (some (x,j,t j)) rs)) _ _ _ e a,
          scanRefines]
        · by_cases m : ∃ i, miss n s t st (unpack n s w) i
          · simp only [dif_pos m]; rfl
          · simp only [dif_neg m]; rfl
        · intro j b ys l eb ay
          subst b
          exact ih _ _ (show j+1+ys.length = 2^n by omega) ay
            (show ys.length = 2^n-(j+1) by omega)
    · simp [finish,drainSpec,e]

theorem streamSpec (q : State n s → I → Option Word × ℕ) (xs : List Bool) (rs : List I) :
    online n s q none xs rs =
      if xs.length = 2^n then some (machine n s q (fun j => xs.getD j false) none rs)
      else none := by
  split
  next h =>
    apply onlineRefines
    · simp [startPos,h]
    · intro k _
      simp [startPos]
  next h => exact wrongLength n s q _ _ _ (Nat.zero_le _) (by simp [startPos,h])
end
end Median.Input
