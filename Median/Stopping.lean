import Median.Balance
namespace Median.Hash
open Finset
open scoped Classical
noncomputable section
variable {L : Nat}

theorem rankExists (m : Nat) (lim : m ≤ 2^L) : m * 3^(3*L+1) < 4^(3*L+1) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ lim)
  clear lim m
  induction L with
  | zero => decide
  | succ l ih =>
    rw [show 3*(l+1)+1 = 3*l+1+3 by omega,pow_add,pow_add,pow_succ 2]
    calc
      _ = 2^l * 3^(3*l+1) * 54 := by ring
      _ < 4^(3*l+1) * 54 := by exact Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ _ := by rw [pow_add 4 (3*l+1) 3]; exact Nat.mul_le_mul_left _ (by decide : 54 ≤ 4^3)

abbrev Space (L : Nat) := Finset (Vec L)
theorem existsFuel (v : Space L) : ∃ n : Nat, v.card * 3^n < 4^n :=
  ⟨3*L+1,rankExists _ (by simpa [Vec,Bit,Fintype.card_fun,ZMod.card] using v.card_le_univ : v.card ≤ 2^L)⟩
def fuel (v : Space L) := Nat.find (existsFuel v)

theorem fuelBound (v : Space L) : fuel v ≤ 3*L+1 :=
  Nat.find_min' _ (rankExists _ (by simpa [Vec,Bit,Fintype.card_fun,ZMod.card] using v.card_le_univ : v.card ≤ 2^L))

theorem monotoneFuel (v w : Space L) (le : w.card ≤ v.card) : fuel w ≤ fuel v :=
  Nat.find_min' _ ((Nat.mul_le_mul_right _ le).trans_lt (Nat.find_spec (existsFuel v)))

theorem fuelDrop (v w : Space L) (p : v.Nonempty) (le : 4*w.card ≤ 3*v.card) :
    fuel w + 1 ≤ fuel v := by
  have h : v.card * 3^fuel v < 4^fuel v := Nat.find_spec (existsFuel v)
  have hv := card_pos.mpr p
  cases e : fuel v with
  | zero => rw [e,pow_zero,pow_zero,mul_one] at h; omega
  | succ n =>
    rw [e,pow_succ,pow_succ] at h
    apply Nat.succ_le_succ
    apply Nat.find_min'
    have a := Nat.mul_le_mul_right (3^n) le
    nlinarith only [a,h]

-- Empty space represents either completed answer. Outputs are analysed separately.
def step (v : Space L) (f : Vec L → Table) (t : Table) (N : Nat) (s : Seed L) : Space L :=
  if h : ∃ x, pool v s (deepest v s) = {x} then
    if e : ∃ i < N, f h.choose i ≠ t i then
      v.filter fun y => Agree (f y) t (Nat.find e+1)
    else ∅
  else v

theorem stepMono (v : Space L) (f : Vec L → Table) (t : Table) (N : Nat) (s : Seed L) :
    step v f t N s ⊆ v := by
  unfold step
  split
  · split
    · exact filter_subset _ _
    · exact empty_subset _
  · exact Subset.rfl

theorem stepGood (v : Space L) (f : Vec L → Table) (t : Table) (N : Nat) (s : Seed L)
    (good : s ∈ goodSeeds v (center v f)) :
    4*(step v f t N s).card ≤ 3*v.card := by
  obtain ⟨x,hx,g⟩ := (mem_filter.mp good).2
  unfold step
  split
  next h =>
    have e : h.choose = x := singleton_injective (h.choose_spec.symm.trans g)
    split
    next z =>
      have a := Nat.find_spec z
      refine reduction v f h.choose (e.symm ▸ hx) t (Nat.find z) ?_ a.2
      intro j hj
      exact Classical.byContradiction fun bad => Nat.find_min z hj ⟨by omega,bad⟩
    simp
  next h => exact False.elim (h ⟨x,g⟩)

-- Sum of attempts and count of unfinished paths over all length-J seed tapes.
variable (f : Vec L → Table) (t : Table) (N : Nat)
def cost (v : Space L) : Nat → Nat
  | 0 => 0
  | j+1 => if v.Nonempty then Fintype.card (Seed L)^(j+1) +
      ∑ s : Seed L, cost (step v f t N s) j else 0

def unfinished (v : Space L) : Nat → Nat
  | 0 => if v.Nonempty then 1 else 0
  | j+1 => if v.Nonempty then ∑ s : Seed L, unfinished (step v f t N s) j else 0

theorem drift (v : Space L) (p : v.Nonempty) :
    3 * Fintype.card (Seed L) + 32 * (∑ s : Seed L, fuel (step v f t N s)) ≤
      32 * (Fintype.card (Seed L) * fuel v) := by
  let G := goodSeeds v (center v f)
  have d (s : Seed L) : (if s ∈ G then 1 else 0) + fuel (step v f t N s) ≤ fuel v := by
    split
    next h => rw [add_comm]; exact fuelDrop _ _ p (stepGood _ _ _ _ _ h)
    rw [zero_add]
    exact monotoneFuel _ _ (card_le_card (stepMono _ _ _ _ _))
  have a := sum_le_sum (s := univ) fun s _ => d s
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,smul_eq_mul,smul_eq_mul,mul_one] at a
  have b : 3*Fintype.card (Seed L) ≤ 32*G.card := centralMass v f p
  omega

theorem expected (v : Space L) (j : Nat) :
    3*cost f t N v j ≤ 32*fuel v * Fintype.card (Seed L)^j := by
  induction j generalizing v with
  | zero => simp [cost]
  | succ j ih =>
    rw [cost]
    split
    next p =>
      let D := Fintype.card (Seed L)
      have a := sum_le_sum (s := univ) fun s _ => ih (step v f t N s)
      rw [← mul_sum,← sum_mul,← mul_sum] at a
      have b := Nat.mul_le_mul_right (D^j) (drift f t N v p)
      change 3 * (D^(j+1) + _) ≤ 32*fuel v*D^(j+1)
      rw [pow_succ,mul_add]
      calc
        _ ≤ 3*(D^j*D) + (32 * ∑ s, fuel (step v f t N s)) * D^j := Nat.add_le_add_left a _
        _ = (3*D + 32 * ∑ s, fuel (step v f t N s)) * D^j := by ring
        _ ≤ _ := b
        _ = _ := by unfold D; ring
    simp

theorem truncated (v : Space L) (j : Nat) :
    unfinished f t N v j ≤ Fintype.card (Seed L)^j ∧
    j * unfinished f t N v j ≤ cost f t N v j := by
  induction j generalizing v with
  | zero => simp [unfinished]; split <;> simp
  | succ j ih =>
    rw [unfinished,cost]
    split
    · have a := sum_le_sum (s := univ) fun s _ => (ih (step v f t N s)).1
      rw [sum_const,card_univ,smul_eq_mul,← pow_succ'] at a
      have b := sum_le_sum (s := univ) fun s _ => (ih (step v f t N s)).2
      rw [← mul_sum] at b
      rw [add_mul,one_mul]
      exact ⟨a,by omega⟩
    simp

theorem tailBound (v : Space L) (j : Nat) :
    j * (3*unfinished f t N v j) ≤ 32*(3*L+1)*Fintype.card (Seed L)^j := by
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (truncated f t N v j).2).trans
    ((expected f t N v j).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (fuelBound v))))

theorem timeout (v : Space L) :
    3*unfinished f t N v (32*(3*L+1)) ≤ Fintype.card (Seed L)^(32*(3*L+1)) :=
  Nat.le_of_mul_le_mul_left (tailBound f t N v _) (by omega)

end
end Median.Hash
