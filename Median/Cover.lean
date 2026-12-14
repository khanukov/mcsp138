import Median.Isolation
open Finset
namespace Median.Hash
variable {n k : Nat}
def clash (h : k ≤ n+1) (x y : Vec n) :=
  univ.filter fun s => cut h s x = cut h s y

theorem collision (h : k ≤ n+1) (x y : Vec n) (ne : x ≠ y) :
    2^k * (clash h x y).card = Fintype.card (Seed n) := by
  let f := fun s => cut h s x - cut h s y
  have onto : Function.Surjective f := by
    intro a
    obtain ⟨s,u,v⟩ := joint h x y ne a 0
    exact ⟨s,by simp [f,u,v]⟩
  have add : ∀ a b, f (a+b) = f a + f b := by
    intro a b
    unfold f
    rw [addCut,addCut]
    funext i
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  simpa [clash,f,Vec,Bit,Fintype.card_fun,ZMod.card,sub_eq_zero] using fibers f add onto

def bad (h : k ≤ n+1) (A : Finset (Vec n)) (x : Vec n) :=
  (A.erase x).biUnion (clash h x)

theorem badHalf (h : k ≤ n+1) (A : Finset (Vec n)) (x : Vec n) (small : 2*A.card ≤ 2^k) :
    2*(bad h A x).card ≤ Fintype.card (Seed n) := by
  have b : 2^k*(bad h A x).card ≤ A.card*Fintype.card (Seed n) := by
    calc
      _ ≤ 2^k * ∑ y ∈ A.erase x, (clash h x y).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ _y ∈ A.erase x, Fintype.card (Seed n) := by
        rw [mul_sum]
        exact sum_congr rfl fun y hy => collision h x y (mem_erase.mp hy).1.symm
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:Nat)^k by positivity)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 2 b).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ small)

def covers (h : k ≤ n+1) (A : Finset (Vec n)) (H : Fin (n+1) → Seed n) :=
  ∀ x ∈ A, ∃ i, ∀ y ∈ A, cut h (H i) x = cut h (H i) y → x = y

theorem coverExists (h : k ≤ n+1) (A : Finset (Vec n)) (small : 2*A.card ≤ 2^k) :
    ∃ H, covers h A H := by
  classical
  let fail := fun x => Fintype.piFinset (fun _ : Fin (n+1) => bad h A x)
  let S := Fintype.card (Seed n)
  have each (x : Vec n) : 2^(n+1)*(fail x).card ≤ S^(n+1) := by
    simp only [fail,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,← mul_pow]
    exact Nat.pow_le_pow_left (badHalf h A x small) _
  have bound : 2^(n+1)*(A.biUnion fail).card < 2^(n+1)*Fintype.card (Fin (n+1) → Seed n) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    calc
      _ ≤ 2^(n+1) * ∑ x ∈ A, (fail x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _x ∈ A, S^(n+1) := by rw [mul_sum]; exact sum_le_sum fun x _ => each x
      _ < _ := by
        rw [sum_const,smul_eq_mul]
        have m : A.card ≤ 2^n := by simpa [Vec,Bit,Fintype.card_fun,ZMod.card] using A.card_le_univ
        exact Nat.mul_lt_mul_of_pos_right (by have : 0 < (2:Nat)^n := (by positivity); rw [pow_succ]; omega) (by unfold S; rw [bits]; positivity)
  have lt := Nat.lt_of_mul_lt_mul_left bound
  have ex : ∃ H, H ∉ A.biUnion fail := by
    by_contra! e
    exact (not_le.mpr lt) (by rw [← card_univ]; exact card_le_card fun a _ => e a)
  obtain ⟨H,hm⟩ := ex
  refine ⟨H,fun x hx => ?_⟩
  by_contra! hn
  apply hm
  apply mem_biUnion.mpr
  refine ⟨x,hx,Fintype.mem_piFinset.mpr (fun i => ?_)⟩
  obtain ⟨y,hy,e,ne⟩ := hn i
  exact mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩

theorem coverBound (h : k ≤ n+1) (A : Finset (Vec n)) (H : Fin (n+1) → Seed n)
    (c : covers h A H) : A.card ≤ (n+1)*2^k := by
  classical
  let idx := fun x : A => (c x x.property).choose
  let tag := fun x : A => (idx x, cut h (H (idx x)) x.val)
  have inj : Function.Injective tag := by
    intro x y e
    have u : idx x = idx y := congrArg Prod.fst e
    have v : cut h (H (idx x)) x.val = cut h (H (idx y)) y.val := congrArg Prod.snd e
    rw [← u] at v
    exact Subtype.ext ((c x x.property).choose_spec _ y.property v)
  simpa [Vec,Bit,Fintype.card_prod,Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective tag inj
end Median.Hash
