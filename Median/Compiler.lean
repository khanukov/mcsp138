import Median.Encoding

open Pnp3.ComplexityInterfaces Pnp3.ComplexityInterfaces.DagCircuit
open Pnp3.Complexity.Uniform.V1 hiding Bitstring
open Pnp3.Complexity.Uniform.V1.Circuit
namespace Median.Compiler
open Encoding
noncomputable section
variable {m a b k : ℕ} (M : UniformTM) (e : ℕ) (p : Bitstring m)

-- Hardwire only the instance. The quantified positions stay free.
def wires (k : ℕ) : Fin (m+k) → DagCircuit k :=
  Fin.append (fun i => constCircuit k (p i)) (fun j => inputProj j)

def compile (k : ℕ) : DagCircuit k :=
  substInputs (runCircuit M e (m+k)) (wires p k)

theorem wireEval (x : Bitstring k) :
    (fun i => eval (wires p k i) x) = Fin.append p x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [wires]

theorem deadline (x : Bitstring k) :
    eval (compile M e p k) x = true ↔
    AcceptsAt M (polyClock e (m+k)) (polyClock e (m+k)) (Fin.append p x) := by
  rw [compile,eval_substInputs,wireEval,runCircuit_accept_iff]

def bound (N : ℕ) := N ^ runCircuitExponent M e + runCircuitExponent M e + 2*N

theorem polySize (k : ℕ) : (compile M e p k).size ≤ bound M e (m+k) := by
  have u (i : Fin (m+k)) : (wires p k i).size ≤ 2 := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [wires]
  apply (size_substInputs_le _ _).trans
  apply Nat.add_le_add (runCircuit_size_le_poly M e _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => u i
  simpa [mul_comm] using h

def truth2 (a b : ℕ) (G : DagCircuit (a+b)) : Prop :=
  ∃ x : Bitstring a, ∀ y : Bitstring b, eval G (Fin.append x y) = true

def truth3 (a b c : ℕ) (G : DagCircuit (a+(b+c))) : Prop :=
  ∃ x : Bitstring a, ∀ y : Bitstring b, ∃ z : Bitstring c,
    eval G (Fin.append x (Fin.append y z)) = true

-- Optional route via Turing machines. The direct compiler in Fixed.lean
-- bypasses these premises entirely. In a uniform
-- reduction M and e must stay fixed across all instances p of each tag.
open scoped Classical
def Implements2 (q : Form2) := ∀ x y, DecidesWithin M
  (polyClock e (m+(q.a.width+q.b.width))) (Fin.append p (Fin.append x y)) (decide (raw2 q x y))
def Implements3 (q : Form3) := ∀ x y z, DecidesWithin M
  (polyClock e (m+(q.a.width+(q.b.width+q.c.width))))
  (Fin.append p (Fin.append x (Fin.append y z))) (decide (raw3 q x y z))

theorem compiledEval (x : Bitstring k) (v : Bool)
    (h : DecidesWithin M (polyClock e (m+k)) (Fin.append p x) v) :
    eval (compile M e p k) x = v := by
  rw [compile,eval_substInputs,wireEval]
  exact runCircuit_eval_of_decidesAt M e _ _ _ ((decidesAt_budget_iff_decidesWithin M _ _).2 h)

theorem compile2 (q : Form2) (h : Implements2 M e p q) :
    holds2 q ↔ truth2 q.a.width q.b.width (compile M e p _) := by
  rw [binary2]
  apply exists_congr
  intro x
  apply forall_congr'
  intro y
  rw [compiledEval M e p _ _ (h x y),decide_eq_true_eq]

theorem compile3 (q : Form3) (h : Implements3 M e p q) :
    holds3 q ↔ truth3 q.a.width q.b.width q.c.width (compile M e p _) := by
  rw [binary3]
  apply exists_congr
  intro x
  apply forall_congr'
  intro y
  apply exists_congr
  intro z
  rw [compiledEval M e p _ _ (h x y z),decide_eq_true_eq]
end
end Median.Compiler
