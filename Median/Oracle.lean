import Std

namespace Median.Oracle
abbrev Word := List Bool

-- Query programs expose only single Boolean answers.
inductive Program (Q A : Type) where
| done (a : A)
| ask (q : Q) (next : Bool → Program Q A)

def run {Q A} (answer : Q → Bool) : Program Q A → A × Nat
| .done a => (a,0)
| .ask q next =>
  let r := run answer (next (answer q))
  (r.1,r.2+1)

def recover (p : Word) : Nat → Program Word Word
| 0 => .done p
| n+1 => .ask (p ++ [false]) fun yes => recover (p ++ [!yes]) n

def Feasible (P : Word → Prop) (p : Word) := ∃ w, P (p ++ w)

theorem recoverExact (P : Word → Prop) (L : Nat) (width : ∀ x, P x → x.length = L)
    (answer : Word → Bool) (spec : ∀ p, answer p = true ↔ Feasible P p)
    (p : Word) (n : Nat) (len : p.length + n = L) (ok : Feasible P p) :
    P (run answer (recover p n)).1 ∧ (run answer (recover p n)).2 = n := by
  induction n generalizing p with
  | zero =>
    obtain ⟨w,h⟩ := ok
    have e := width _ h
    rw [List.length_append] at e
    have z : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    simpa [recover,run] using h
  | succ n ih =>
    let b := answer (p ++ [false])
    have next : Feasible P (p ++ [!b]) := by
      cases e : b with
      | true => exact (spec _).mp e
      | false =>
        obtain ⟨w,h⟩ := ok
        have a := width _ h
        rw [List.length_append] at a
        cases w with
        | nil => simp at a; omega
        | cons c w =>
          cases c
          · have z : b = true := (spec _).mpr ⟨w, by simpa using h⟩
            simp [e] at z
          · exact ⟨w,by simpa using h⟩
    obtain ⟨h,k⟩ := ih _ (by simp; omega) next
    exact ⟨h,congrArg Nat.succ k⟩

-- One external code, an address and an actual bit describe the entire test.
structure State where
  old : Word
  pos : Nat
  bit : Bool

structure Model where
  L : Nat
  N : Nat
  valid : Word → Bool
  eval : Word → Nat → Bool

def row (M : Model) (st : Option State) (w : Word) (x : Nat) : Bool :=
  (w.length == M.L) && M.valid w && match st with
  | none => true
  | some s => (M.eval w s.pos == s.bit) &&
    (decide (s.pos ≤ x) || M.eval w x == M.eval s.old x)

def member (M : Model) (s : Option State) (w : Word) :=
  ∀ x : Fin (M.N+1), row M s w x

theorem compact (M : Model) (s : State) (bound : s.pos < M.N) (w : Word) :
    member M (some s) w ↔ w.length = M.L ∧ M.valid w ∧ M.eval w s.pos = s.bit ∧
      ∀ x < s.pos, M.eval w x = M.eval s.old x := by
  simp only [member,row,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    have a := h ⟨0,by omega⟩
    refine ⟨a.1.1,a.1.2,a.2.1,fun x hx => ?_⟩
    exact (h ⟨x,by omega⟩).2.2.resolve_left (by simp; omega)
  · rintro ⟨l,v,b,h⟩ x
    exact ⟨⟨l,v⟩,b,Decidable.or_iff_not_imp_left.mpr fun e => h _ (by omega)⟩

def bucket (M : Model) (s : Option State) (hit : Word → Bool) (w : Word) :=
  member M s w ∧ hit w = true

def one (M : Model) (s : Option State) (hit : Word → Bool) (p : Word) :=
  ∃ w : Word, w.length = M.L ∧ (∃ z, w = p ++ z) ∧ hit w = true ∧
    ∀ x : Fin (M.N+1), row M s w x = true

def two (M : Model) (s : Option State) (hit : Word → Bool) :=
  ∃ u v : Word, u.length = M.L ∧ v.length = M.L ∧ u ≠ v ∧ hit u = true ∧ hit v = true ∧
    ∀ x : Fin (M.N+1), row M s u x = true ∧ row M s v x = true

theorem width (M : Model) (s : Option State) (hit : Word → Bool)
    (w : Word) (h : bucket M s hit w) : w.length = M.L := by
  have a := h.1 ⟨0,by omega⟩
  simp only [row,Bool.and_eq_true,beq_iff_eq] at a
  exact a.1.1

theorem oneSpec (M : Model) (s : Option State) (hit : Word → Bool) (p : Word) :
    one M s hit p ↔ Feasible (bucket M s hit) p := by
  constructor
  · rintro ⟨w,_,⟨z,rfl⟩,a,b⟩
    exact ⟨z,b,a⟩
  · rintro ⟨z,h⟩
    exact ⟨_,width M s hit _ h,⟨z,rfl⟩,h.2,h.1⟩

theorem twoSpec (M : Model) (s : Option State) (hit : Word → Bool) :
    two M s hit ↔ ∃ u v, u ≠ v ∧ bucket M s hit u ∧ bucket M s hit v := by
  constructor
  · rintro ⟨u,v,_,_,d,a,b,h⟩
    exact ⟨u,v,d,⟨fun x => (h x).1,a⟩,fun x => (h x).2,b⟩
  · rintro ⟨u,v,d,a,b⟩
    exact ⟨u,v,width M s hit _ a,width M s hit _ b,d,a.2,b.2,fun x => ⟨a.1 x,b.1 x⟩⟩
end Median.Oracle
