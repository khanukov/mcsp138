import Median.Ports
import Median.Gates
import Mathlib.Algebra.BigOperators.Fin
namespace Median.Parity
open Straight Hash Ports
variable {L : ℕ} {x : Inputs} {z w : Ref L} {u v : Vec L}

def conj {m : ℕ} (f : Fin m → E) : E := (List.ofFn f).foldr both (tt true)
def parity {m : ℕ} (f : Fin m → E) : E := (List.ofFn f).foldr (E.op .xor) (tt false)

theorem conjEv (x : Inputs) (r : List Bool) (m : ℕ) (f : Fin m → E) :
    test x r (conj f) = true ↔ ∀ i, test x r (f i) = true := by
  induction m with
  | zero => simp [conj]
  | succ m ih =>
    rw [conj,List.ofFn_succ,List.foldr_cons,Fin.forall_fin_succ,testAnd,Bool.and_eq_true]
    exact and_congr Iff.rfl (ih _)

theorem parityEv (h : Represents x z u) (r : List Bool) :
    ev x r (parity z) = (∑ i, u i).val := by
  induction L with
  | zero => simp [parity,tt,Bit]
  | succ k ih =>
    have e (a b : Bit) : oper .xor a.val b.val = (a+b).val := by
      exact (show ∀ a b : Bit, oper .xor a.val b.val = (a+b).val by decide) a b
    rw [parity,List.ofFn_succ,List.foldr_cons,ev,h 0 r,Fin.sum_univ_succ]
    have hz : Represents x (fun i : Fin k => z i.succ) (fun i => u i.succ) :=
      fun i => h i.succ
    rw [show (List.ofFn fun i : Fin k => z i.succ).foldr (E.op .xor) (tt false) =
      parity (fun i : Fin k => z i.succ) from rfl,ih hz,e]

def same (z w : Ref L) := conj (fun i => eqw (z i) (w i))

theorem sameEv (h : Represents x z u) (g : Represents x w v) (r : List Bool) :
    test x r (same z w) = true ↔ u = v := by
  rw [same,conjEv]
  simp only [testEq,h _ r,g _ r,beq_iff_eq]
  exact ⟨fun p => funext fun i => ZMod.val_injective _ (p i),by rintro rfl i; rfl⟩

abbrev Key (m : ℕ) := Ref (m+m) × Ref (m+1)
def key (m : ℕ) (p : V) : Key m := (refs p (m+m),refs (shift p (m+m)) (m+1))
def constant (s : Seed L) : Key L := (fixed s.1,fixed s.2)
def KeyRep (x : Inputs) (a : Key L) (s : Seed L) :=
  Represents x a.1 s.1 ∧ Represents x a.2 s.2
theorem keySpec {p : V} {s : Seed L} (h : Has x p (Encoding.seed L) s) :
    KeyRep x (key L p) s := ⟨vec (fst h),vec (snd h)⟩
theorem constSpec (x : Inputs) (s : Seed L) :
    KeyRep x (constant s) s := ⟨fixedRep x _,fixedRep x _⟩

def hashBit (a : Key L) (z : Ref L) (i : Fin (L+1)) : E :=
  .op .xor (parity (fun j => both (a.1 (diag i j)) (z j))) (a.2 i)

theorem hashEv (h : Represents x z u) {a : Key L} {s : Seed L} (g : KeyRep x a s)
    (i : Fin (L+1)) (r : List Bool) :
    ev x r (hashBit a z i) = (output s u i).val := by
  have b : Represents x (fun j => both (a.1 (diag i j)) (z j))
      (fun j => s.1 (diag i j) * u j) := by
    intro j t
    rw [both,ev,g.1 _ t,h _ t]
    exact (show ∀ c d : Bit, oper .land c.val d.val = (c*d).val by decide) _ _
  rw [hashBit,ev,parityEv b,g.2 _ r]
  exact (show ∀ c d : Bit, oper .xor c.val d.val = (c+d).val by decide)
    (linear s.1 u i) (s.2 i)

def cutEq (k : E) (f g : Fin (L+1) → E) : E :=
  conj (fun i => either (lew k (.val i.val)) (eqw (f i) (g i)))

theorem cutEv {k : ℕ} {d : E} (hd : Holds x d k) (l : k ≤ L+1)
    {f g : Fin (L+1) → E} {a b : Vec (L+1)}
    (hf : Represents x f a) (hg : Represents x g b) (r : List Bool) :
    test x r (cutEq d f g) = true ↔
      (fun i : Fin k => a (Fin.castLE l i)) = (fun i => b (Fin.castLE l i)) := by
  rw [cutEq,conjEv]
  simp only [testOr,testLe,testEq,hd r,hf _ r,hg _ r,evVal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · intro p
    funext i
    exact ZMod.val_injective _ ((p (i.castLE l)).resolve_left (not_le.mpr i.isLt))
  intro p i
  by_cases t : i.val < k
  · exact Or.inr (congrArg ZMod.val (congrFun p ⟨i.val,t⟩))
  exact Or.inl (le_of_not_gt t)

def hit (a : Key L) (z : Ref L) (j : ℕ) :=
  cutEq (.val j) (hashBit a z) (fun _ => .val 0)

theorem hitEv (h : Represents x z u) {s : Seed L} {k : ℕ} (l : k ≤ L+1) (r : List Bool) :
    test x r (hit (constant s) z k) = true ↔ cut l s u = 0 :=
  cutEv (d := .val k) (fun _ => rfl) l
    (f := hashBit (constant s) z) (g := fun _ => .val 0) (a := output s u) (b := 0)
    (hashEv h (constSpec x s)) (fun _ _ => rfl) r

def starts : List Bool → List E → E
  | [], _ => tt true
  | _::_, [] => tt false
  | b::p, a::l => both (if b then a else neg a) (starts p l)

theorem startsEv (x : Inputs) (r : List Bool) (p : List Bool) (l : List E) :
    test x r (starts p l) = true ↔ p <+: l.map (test x r) := by
  induction p generalizing l with
  | nil => simp [starts]
  | cons b p ih =>
    cases l with
    | nil => simp [starts]
    | cons a l =>
      rw [starts,testAnd,Bool.and_eq_true,ih,List.map_cons,List.cons_prefix_cons]
      cases b <;> simp only [if_true,Bool.false_eq_true,ite_false,testNeg]
        <;> cases test x r a <;> simp

theorem prefixEv (h : Represents x z v) (r : List Bool) (p : List Bool) :
    test x r (starts p (List.ofFn z)) = true ↔ p <+: word v := by
  rw [startsEv,List.map_ofFn,word]
  have eq : test x r ∘ z = fun i => decide (v i = 1) := by
    funext i
    simp only [Function.comp_apply,test,h i r]
    exact (show ∀ c : Bit, Straight.flag c.val = decide (c = 1) by decide) _
  rw [eq]
end Median.Parity
