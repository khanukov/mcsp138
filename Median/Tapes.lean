import Median.Stream
open Finset
namespace Median.Hash
open scoped Classical
noncomputable section
variable {L : Nat} (f : Vec L → Table) (t : Table) (N : Nat)

def late (V : Space L) (ss : List (Seed L)) : Nat :=
  if drive chooseR f t N V ss = none then 1 else 0

theorem lateStep (V : Space L) (p : V.Nonempty) (s : Seed L) (ss : List (Seed L)) :
    late f t N V (s::ss) = late f t N (step V f t N s) ss := by
  unfold late
  rw [drive,if_pos p]
  unfold chooseR step
  by_cases h : ∃ x, pool V s (deepest V s) = {x}
  · simp only [dif_pos h]
    by_cases a : Agree (f h.choose) t N
    · have b : ¬∃ i < N, f h.choose i ≠ t i := fun ⟨i,hi,e⟩ => e (a i hi)
      cases ss <;> simp [a,b,drive]
    simp only [if_neg a,advance]
  simp only [dif_neg h]

theorem splitTapes (g : List (Seed L) → Nat) (j : Nat) :
    (∑ u : Fin (j+1) → Seed L, g (List.ofFn u)) =
    ∑ s : Seed L, ∑ u : Fin j → Seed L, g (s::List.ofFn u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => Seed L)),Fintype.sum_prod_type]
  simp [List.ofFn_succ,Fin.consEquiv]

theorem actualTimeout (V : Space L) (j : Nat) :
    (∑ u : Fin j → Seed L, late f t N V (List.ofFn u)) = unfinished f t N V j := by
  induction j generalizing V with
  | zero => by_cases h : V.Nonempty <;> simp [late,drive,unfinished,h]
  | succ j ih =>
    rw [splitTapes,unfinished]
    split
    next p => simp_rw [lateStep f t N V p,ih]
    next h => simp [late,drive,h,List.ofFn_succ]

def used (V : Space L) : List (Seed L) → Nat
| [] => 0
| s::ss => if V.Nonempty then 1 + used (step V f t N s) ss else 0

theorem actualCost (V : Space L) (j : Nat) :
    (∑ u : Fin j → Seed L, used f t N V (List.ofFn u)) = cost f t N V j := by
  induction j generalizing V with
  | zero => simp [used,cost]
  | succ j ih =>
    rw [splitTapes,cost]
    by_cases p : V.Nonempty
    · simp only [used,if_pos p,sum_add_distrib,ih,sum_const,card_univ,nsmul_eq_mul,
        Fintype.card_fun,Fintype.card_fin,mul_one,pow_succ',Nat.cast_id]
    simp [used,p]

theorem cappedSearch (V : Space L) :
    let j := 32*(3*L+1)
    3*(∑ u : Fin j → Seed L, late f t N V (List.ofFn u)) ≤ Fintype.card (Fin j → Seed L) := by
  simp only [actualTimeout,Fintype.card_fun,Fintype.card_fin]
  exact timeout f t N V
end
end Median.Hash
