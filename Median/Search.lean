import Median.Quantifiers
import Median.Balance
import Median.Oracle
namespace Median.Hash
open Finset Oracle
open scoped Classical
variable {L : Nat}
noncomputable section

def halves (v : Finset (Vec L)) (r : Vec L → Vec L → Prop) :=
  v.filter fun x => v.card < 2*(side v r x).card

theorem few (v : Finset (Vec L)) (p : v.Nonempty) (r : Vec L → Vec L → Prop)
    (a : ∀ x y, r x y → ¬ r y x) (t : ∀ x y z, r x y → r y z → r x z) :
    2*(halves v r).card < v.card := by
  by_cases h : (halves v r).Nonempty
  · obtain ⟨x,hx,e⟩ := extreme r a t _ h
    have d : Disjoint (halves v r) (side v r x) :=
      disjoint_left.mpr fun y hy w => e y hy (mem_filter.mp w).2
    have sub : halves v r ∪ side v r x ⊆ v :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have b := card_le_card sub
    rw [card_union_of_disjoint d] at b
    have := (mem_filter.mp hx).2
    omega
  rw [not_nonempty_iff_eq_empty.mp h]
  simpa using card_pos.mpr p

theorem medianCode (v : Finset (Vec L)) (p : v.Nonempty) (f : Vec L → Table) :
    ∃ x ∈ v, 2*(side v (low f) x).card ≤ v.card ∧ 2*(side v (high f) x).card ≤ v.card := by
  have l := few v p (low f) (fun _ _ => asymmetric) (fun _ _ _ => transBefore)
  have r := few v p (high f) (fun _ _ => asymmetric) (fun _ _ _ a b => transBefore b a)
  have u := card_union_le (halves v (low f)) (halves v (high f))
  by_contra! bad
  have sb : v ⊆ halves v (low f) ∪ halves v (high f) := by
    intro x m
    simp only [mem_union,halves,mem_filter,m,true_and]
    have := bad x m
    omega
  have := card_le_card sb
  omega

-- Binary search with two opposite endpoint answers, without monotonicity.
def bisect (a b : Nat) : Nat → Program Nat Nat
  | 0 => .done a
  | j+1 => .ask ((a+b)/2) fun small =>
      if small then bisect a ((a+b)/2) j else bisect ((a+b)/2) b j

theorem adjacent (ans : Nat → Bool) (a b j : Nat) (h : a < b) (width : b-a ≤ 2^j)
    (lo : ans a = false) (hi : ans b = true) :
    let p := run ans (bisect a b j)
    a ≤ p.1 ∧ p.1 < b ∧ ans p.1 = false ∧ ans (p.1+1) = true ∧ p.2 = j := by
  induction j generalizing a b with
  | zero =>
    have eq : b = a+1 := by simp at width; omega
    simp [bisect,run,lo,← eq,hi,h]
  | succ j ih =>
    rw [pow_succ] at width
    by_cases e : b = a+1
    · have g : (a+b)/2 = a := by omega
      have z := ih a b h (by have p : 0 < (2:Nat)^j := by positivity
                             omega) lo hi
      simpa [bisect,run,g,lo] using z
    cases g : ans ((a+b)/2)
    · have z := ih ((a+b)/2) b (by omega) (by omega) g hi
      simp [bisect,run,g]
      simp only at z
      exact ⟨by have := z.1; omega,z.2⟩
    · have z := ih a ((a+b)/2) (by omega) (by omega) lo g
      simp [bisect,run,g]
      simp only at z
      exact ⟨z.1,by have := z.2.1; omega,z.2.2⟩

def answer (V : Finset (Vec L)) (m : Nat) := decide (2^L < m ∨ certificate V m)
def threshold (V : Finset (Vec L)) := (run (answer V) (bisect 1 (2^L+1) L)).1

theorem estimate (V : Finset (Vec L)) (p : V.Nonempty) :
    V.card ≤ threshold V ∧ 15*threshold V < 16*V.card := by
  classical
  have pos := card_pos.mpr p
  have lim : V.card ≤ 2^L := by simpa [Vec,Bit,Fintype.card_fun,ZMod.card] using V.card_le_univ
  have lo : answer V 1 = false := by simp [answer,largeNoCert V 1 (by omega) pos]
  -- Above the universe take the known true sentinel, independent of gap answers.
  have hi : answer V (2^L+1) = true := by simp [answer]
  obtain ⟨a,b,c,d,_⟩ := adjacent (answer V) 1 (2^L+1) L (by omega) (by omega) lo hi
  change 1 ≤ threshold V at a
  change threshold V < 2^L+1 at b
  change answer V (threshold V) = false at c
  change answer V (threshold V+1) = true at d
  simp only [answer,decide_eq_true_eq,decide_eq_false_iff_not] at c d
  constructor
  · by_contra! e
    exact d.elim (by omega) (largeNoCert V _ (by omega) e)
  · by_contra! e
    exact c (Or.inr (smallCert V _ a e))

def passing (V : Finset (Vec L)) (f : Vec L → Table) (U : Nat) (x : Vec L) :=
  x ∈ V ∧ certificate (side V (low f) x) ((2*U+2)/3) ∧
    certificate (side V (high f) x) ((2*U+2)/3)

theorem passingExists (V : Finset (Vec L)) (f : Vec L → Table) (p : V.Nonempty) :
    ∃ x, passing V f (threshold V) x := by
  obtain ⟨a,b⟩ := estimate V p
  have m := card_pos.mpr p
  obtain ⟨x,h,l,r⟩ := medianCode V p f
  exact ⟨x,h,smallCert _ _ (by omega) (by omega),smallCert _ _ (by omega) (by omega)⟩

theorem passingCentral (V : Finset (Vec L)) (f : Vec L → Table) (p : V.Nonempty)
    (x : Vec L) (ok : passing V f (threshold V) x) : x ∈ center V f := by
  classical
  obtain ⟨a,b⟩ := estimate V p
  have m := card_pos.mpr p
  obtain ⟨mem,l,r⟩ := ok
  have d : 0 < (2*threshold V+2)/3 := by omega
  have u := lt_of_not_ge fun e => largeNoCert _ _ d e l
  have w := lt_of_not_ge fun e => largeNoCert _ _ d e r
  simp only [center,mem_sdiff,mem_union,tailSet,mem_filter,mem,true_and,not_or,not_lt]
  constructor <;> omega

def word (x : Vec L) : Word := List.ofFn fun i => decide (x i = 1)
def codes (P : Vec L → Prop) (w : Word) := ∃ x, P x ∧ word x = w
def askPrefix (P : Vec L → Prop) (p : Word) := decide (Feasible (codes P) p)
def pick (P : Vec L → Prop) := run (askPrefix P) (recover [] L)

theorem wordInj : Function.Injective (word (L := L)) := by
  intro x y e
  have a := List.ofFn_injective e
  funext i
  have eq := congrFun a i
  exact (show ∀ u v : Bit, decide (u=1) = decide (v=1) → u=v by decide) _ _ eq

theorem pickSpec (P : Vec L → Prop) (p : ∃ x, P x) :
    (∃ x, P x ∧ word x = (pick P).1) ∧ (pick P).2 = L := by
  obtain ⟨x,h⟩ := p
  exact recoverExact (codes P) L (by rintro _ ⟨z,_,rfl⟩; simp [word]) (askPrefix P)
    (fun _ => decide_eq_true_iff) [] L (by simp) ⟨word x,x,h,rfl⟩

theorem deterministic (V : Finset (Vec L)) (f : Vec L → Table) (p : V.Nonempty) :
    let q := run (answer V) (bisect 1 (2^L+1) L)
    let w := pick (passing V f q.1)
    (∃ x ∈ center V f, word x = w.1) ∧ q.2 + w.2 = 2*L := by
  have pos := card_pos.mpr p
  have lim : V.card ≤ 2^L := by simpa [Vec,Bit,Fintype.card_fun,ZMod.card] using V.card_le_univ
  have lo : answer V 1 = false := by simp [answer,largeNoCert V 1 (by omega) pos]
  have hi : answer V (2^L+1) = true := by simp [answer]
  have a := adjacent (answer V) 1 (2^L+1) L (by omega) (by omega) lo hi
  obtain ⟨⟨x,h,e⟩,c⟩ := pickSpec _ (passingExists V f p)
  exact ⟨⟨x,passingCentral _ _ p x h,e⟩,by rw [a.2.2.2.2]; exact (congrArg (L+·) c).trans (by omega)⟩
end
end Median.Hash
