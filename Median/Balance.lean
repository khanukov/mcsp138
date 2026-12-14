import Median.Isolation
namespace Median.Hash
open Finset
open scoped Classical
variable {A : Type}

noncomputable def side (v : Finset A) (r : A → A → Prop) (x : A) :=
  v.filter fun y => r y x

theorem extreme (r : A → A → Prop) (asym : ∀ x y, r x y → ¬ r y x)
    (tr : ∀ x y z, r x y → r y z → r x z)
    (v : Finset A) (pos : v.Nonempty) : ∃ x ∈ v, ∀ y ∈ v, ¬ r y x := by
  induction v using Finset.induction_on with
  | empty => simp at pos
  | @insert a v _ ih =>
    by_cases h : v.Nonempty
    · obtain ⟨x,hx,e⟩ := ih h
      by_cases g : r a x
      · refine ⟨a,mem_insert_self _ _,fun y hy t => ?_⟩
        rcases mem_insert.mp hy with rfl|m
        · exact asym y y t t
        exact e y m (tr y a x t g)
      refine ⟨x,mem_insert_of_mem hx,fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|m
      · exact g
      exact e y m
    rw [not_nonempty_iff_eq_empty.mp h,insert_empty_eq]
    exact ⟨a,mem_singleton_self _,by simpa using (show ¬r a a from fun t => asym a a t t)⟩

noncomputable def tailSet (v : Finset A) (r : A → A → Prop) :=
  v.filter fun x => 3*v.card < 4*(side v r x).card

theorem tailSmall (v : Finset A) (r : A → A → Prop) (asym : ∀ x y, r x y → ¬ r y x)
    (tr : ∀ x y z, r x y → r y z → r x z) :
    4*(tailSet v r).card ≤ v.card := by
  by_cases h : (tailSet v r).Nonempty
  · obtain ⟨x,hx,e⟩ := extreme r asym tr _ h
    have d : Disjoint (tailSet v r) (side v r x) :=
      disjoint_left.mpr fun y hy t => e y hy (mem_filter.mp t).2
    have sub : tailSet v r ∪ side v r x ⊆ v :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have b := card_le_card sub
    rw [card_union_of_disjoint d] at b
    have := (mem_filter.mp hx).2
    omega
  rw [not_nonempty_iff_eq_empty.mp h]
  simp

theorem transBefore {a b c : Table} (u : Before a b) (v : Before b c) : Before a c := by
  obtain ⟨i,p,x,y⟩ := u
  obtain ⟨j,q,z,w⟩ := v
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact ⟨i,fun l h => (p l h).trans (q l (by omega)),x,(q i e).symm.trans y⟩
  · subst j; simp_all
  exact ⟨j,fun l h => (p l (by omega)).trans (q l h),(p j e).trans z,w⟩

def low (f : A → Table) (x y : A) := Before (f x) (f y)
def high (f : A → Table) (x y : A) := Before (f y) (f x)
noncomputable def center [DecidableEq A] (v : Finset A) (f : A → Table) :=
  v \ (tailSet v (low f) ∪ tailSet v (high f))

theorem halfCenter [DecidableEq A] (v : Finset A) (f : A → Table) : v.card ≤ 2*(center v f).card := by
  have l := tailSmall v (low f) (fun _ _ => asymmetric) (fun _ _ _ => transBefore)
  have r := tailSmall v (high f) (fun _ _ => asymmetric) (fun _ _ _ a b => transBefore b a)
  have u := card_union_le (tailSet v (low f)) (tailSet v (high f))
  unfold center
  have sb : tailSet v (low f) ∪ tailSet v (high f) ⊆ v := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [card_sdiff sb]
  omega

theorem centralMass {L : Nat} (v : Finset (Vec L)) (f : Vec L → Table) (h : v.Nonempty) :
    3 * Fintype.card (Seed L) ≤ 32*(goodSeeds v (center v f)).card := by
  rw [bits]
  exact probability _ _ sdiff_subset h (halfCenter v f)

theorem reduction [DecidableEq A] (v : Finset A) (f : A → Table) (c : A) (hc : c ∈ center v f)
    (t : Table) (i : Nat) (eq : Agree (f c) t i) (err : f c i ≠ t i) :
    4*(v.filter fun x => Agree (f x) t (i+1)).card ≤ 3*v.card := by
  obtain ⟨m,b⟩ := mem_sdiff.mp hc
  simp only [mem_union,tailSet,mem_filter,m,true_and,not_or,not_lt] at b
  cases a : f c i
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) b.2
    intro x hx
    obtain ⟨u,g⟩ := mem_filter.mp hx
    obtain ⟨p,r⟩ := (replacement eq _).mp g
    exact mem_filter.mpr ⟨u,i,fun j hj => (p j hj).symm,a,by cases h : t i <;> simp_all⟩
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) b.1
    intro x hx
    obtain ⟨u,g⟩ := mem_filter.mp hx
    obtain ⟨p,r⟩ := (replacement eq _).mp g
    exact mem_filter.mpr ⟨u,i,p,by cases h : t i <;> simp_all,a⟩
end Median.Hash
