import Median.Resources
open Pnp3.ComplexityInterfaces
namespace Median.Boolean
open Wire Measure Straight Ports Fixed

-- Usual propositional formula matrices over two or three named blocks.
-- A zero-length last block gives the two-block fragment.
inductive Formula (a b c : ℕ) where
  | x (i : Fin a)
  | y (i : Fin b)
  | z (i : Fin c)
  | const (v : Bool)
  | inv (p : Formula a b c)
  | con (p q : Formula a b c)
  | dis (p q : Formula a b c)

variable {a b c : ℕ}

def eval (u : Bitstring a) (v : Bitstring b) (w : Bitstring c) : Formula a b c → Bool
  | .x i => u i
  | .y i => v i
  | .z i => w i
  | .const d => d
  | .inv p => !(eval u v w p)
  | .con p q => eval u v w p && eval u v w q
  | .dis p q => eval u v w p || eval u v w q

def translate : Formula a b c → E
  | .x i => .port 0 (.val i.val)
  | .y i => .port 1 (.val i.val)
  | .z i => .port 2 (.val i.val)
  | .const d => tt d
  | .inv p => neg (translate p)
  | .con p q => both (translate p) (translate q)
  | .dis p q => either (translate p) (translate q)

def nodes : Formula a b c → ℕ
  | .x _ | .y _ | .z _ | .const _ => 1
  | .inv p => 1 + nodes p
  | .con p q | .dis p q => 1 + nodes p + nodes q

theorem translation (f : Formula a b c) (u : Bitstring a) (v : Bitstring b) (w : Bitstring c) :
    test (inputs u v w) [] (translate f) = eval u v w f := by
  induction f with
  | x i | y i | z i => simp [translate,test,ev,inputs,fill,eval]
  | const d => simp [translate,eval]
  | inv p h => simp [translate,eval,h]
  | con p q h k | dis p q h k => simp [translate,eval,h,k]

def reduce (f : Formula a b c) : Oracle.Word := write ⟨a,b,c,translate f⟩

theorem qbf3 (f : Formula a b c) :
    L3 (reduce f) ↔ ∃ u, ∀ v, ∃ w, eval u v w f = true := by
  simp [L3,reduce,round,yes,Fixed.run,translation]

theorem qbf2 (f : Formula a b 0) :
    L2 (reduce f) ↔ ∃ u, ∀ v, eval u v Fin.elim0 f = true := by
  have eq := twoTruth a b (translate f)
  change L2 (write (two a b (translate f))) ↔ _
  simp only [L2,round,Option.some.injEq,exists_eq_left',true_and]
  rw [eq]
  simp [two,translation]

theorem bytes (f : Formula a b c) :
    (reduce f).length ≤ a+b+c+3+(20+2*(a+b+c))*nodes f := by
  have p : m (translate f) ≤ (20+2*(a+b+c))*nodes f := by
    induction f with
    | x i | y i | z i =>
      simp only [translate,mPort,nodes,mul_one]
      have := lit i
      have := numLen 0 2 (by decide)
      have := numLen 1 2 (by decide)
      have := numLen 2 2 (by decide)
      omega
    | const d => rw [translate,nodes,mul_one]; have := mTT d; omega
    | inv p ih =>
      rw [translate,neg,mOp,idOp,mZero,nodes,Nat.mul_add,mul_one]
      omega
    | con p q ih jh | dis p q ih jh =>
      simp only [translate,both,either,mOp,idOp,nodes,Nat.mul_add,mul_one] at ih jh ⊢
      omega
  simp only [reduce,write,List.length_append,unaryLength]
  unfold m at p
  omega

def opsBudget (e : E) (x : Inputs) (M : ℕ) := Resources.ops e ≤ M ∧ Resources.peak x [] e ≤ M

theorem genericBudget (q : Job) (x : Inputs) :
    q.a + q.b + q.c ≤ (write q).length ∧
    opsBudget q.body x (write q).length := by
  have u := Resources.visits q.body
  have v := Resources.peakBound x [] q.body
  simp only [m,List.length_nil] at u v
  simp only [opsBudget,write,List.length_append,unaryLength]
  omega
end Median.Boolean
