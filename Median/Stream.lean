import Median.Selectors
import Median.Limits
open Finset
namespace Median.Hash
open scoped Classical
noncomputable section
variable {L : Nat}

-- .none outside is timeout. Inner .none is certified rejection.
def sound (V : Space L) (f : Vec L → Table) (t : Table) (N : Nat) :
    Option (Option (Vec L)) → Prop
| none => True
| some none => ∀ x ∈ V, ¬Agree (f x) t N
| some (some x) => x ∈ V ∧ Agree (f x) t N

def advance (V : Space L) (f : Vec L → Table) (t : Table) (N : Nat) (c : Vec L) : Space L :=
  if e : ∃ i < N, f c i ≠ t i then
    V.filter fun y => Agree (f y) t (Nat.find e+1)
  else ∅

def chooseD (V : Space L) (f : Vec L → Table) : Option (Vec L) :=
  if p : V.Nonempty then some (Classical.choose (deterministic V f p).1) else none

def chooseR (V : Space L) (s : Seed L) : Option (Vec L) :=
  if h : ∃ x, pool V s (deepest V s) = {x} then some h.choose else none

theorem chosenR (V : Space L) (s : Seed L) (x : Vec L) (e : chooseR V s = some x) :
    x ∈ V := by
  unfold chooseR at e
  split at e
  next h =>
    have m : h.choose ∈ pool V s (deepest V s) := by exact (show ∀ a : Vec L, pool V s (deepest V s) = {a} → a ∈ pool V s (deepest V s) from fun a g => by rw [g]; simp) _ h.choose_spec

    exact (Option.some.inj e) ▸ (mem_filter.mp m).1
  contradiction

def drive {I : Type} (select : Space L → I → Option (Vec L))
    (f : Vec L → Table) (t : Table) (N : Nat) (V : Space L) :
    List I → Option (Option (Vec L))
| [] => if V.Nonempty then none else some none
| s::ss => if V.Nonempty then
    match select V s with
    | none => drive select f t N V ss
    | some c => if Agree (f c) t N then some (some c)
                else drive select f t N (advance V f t N c) ss
  else some none

theorem driveSound {I : Type} (select : Space L → I → Option (Vec L))
    (valid : ∀ V i x, select V i = some x → x ∈ V)
    (f : Vec L → Table) (t : Table) (N : Nat) (V : Space L) (ss : List I) :
    sound V f t N (drive select f t N V ss) := by
  classical
  induction ss generalizing V with
  | nil =>
    rw [drive]
    split
    · trivial
    next h => simp [sound,not_nonempty_iff_eq_empty.mp h]
  | cons s ss ih =>
    rw [drive]
    split
    next p =>
      cases e : select V s with
      | none => exact ih V
      | some c =>
        simp only
        split
        next h => exact ⟨valid V s c e,h⟩
        next h =>
          have a := ih (advance V f t N c)
          have b : ∃ i < N, f c i ≠ t i := by simpa [Agree] using h
          unfold advance at *
          simp only [dif_pos b] at *
          have keep (x : Vec L) (hx : Agree (f x) t N) : Agree (f x) t (Nat.find b+1) :=
            fun i hi => hx i (by have := (Nat.find_spec b).1; omega)
          generalize drive _ _ _ _ _ _ = out at *
          match out with
          | none => trivial
          | some none => exact fun x m g => a x (mem_filter.mpr ⟨m,keep x g⟩) g
          | some (some x) => exact ⟨(mem_filter.mp a.1).1,a.2⟩
    next h => simp [sound,not_nonempty_iff_eq_empty.mp h]

theorem deterministicEnds (f : Vec L → Table) (t : Table) (N : Nat)
    (V : Space L) (ss : List Unit) (b : fuel V ≤ ss.length) :
    drive (fun v _ => chooseD v f) f t N V ss ≠ none := by
  classical
  induction ss generalizing V with
  | nil =>
    rw [drive]
    split
    next p =>
      have a : V.card*3^fuel V < 4^fuel V := Nat.find_spec (existsFuel V)
      have z : fuel V = 0 := by simpa using b
      rw [z,pow_zero,pow_zero,mul_one] at a
      have := card_pos.mpr p
      omega
    simp
  | cons s ss ih =>
    rw [drive]
    split
    next p =>
      let x := Classical.choose (deterministic V f p).1
      have hx : x ∈ center V f := (Classical.choose_spec (deterministic V f p).1).1
      have eq : chooseD V f = some x := dif_pos p
      simp only [eq]
      split
      · simp
      next d =>
        apply ih
        have bad : ∃ i < N, f x i ≠ t i := by simpa [Agree] using d
        have a := Nat.find_spec bad
        have first : Agree (f x) t (Nat.find bad) :=
          fun i hi => Classical.byContradiction fun m => Nat.find_min bad hi ⟨by omega,m⟩
        have drop := fuelDrop _ _ p (reduction _ _ _ hx t _ first a.2)
        rw [advance,dif_pos bad]
        simp only [List.length_cons] at b
        omega
    simp

theorem deterministicSearch (f : Vec L → Table) (t : Table) (N : Nat) (V : Space L) :
    let r := drive (fun v _ => chooseD v f) f t N V (List.replicate (3*L+1) ())
    r ≠ none ∧ sound V f t N r := by
  refine ⟨deterministicEnds _ _ _ _ _ (by simpa using fuelBound V),driveSound _ ?_ _ _ _ _ _⟩
  intro v _ x e
  unfold chooseD at e
  split at e
  next p =>
    have a := (Classical.choose_spec (deterministic v f p).1).1
    exact (Option.some.inj e) ▸ (mem_sdiff.mp a).1
  contradiction

theorem randomizedSearch (f : Vec L → Table) (t : Table) (N : Nat) (V : Space L)
    (ss : List (Seed L)) : sound V f t N (drive chooseR f t N V ss) :=
  driveSound _ chosenR _ _ _ _ _

end
end Median.Hash
