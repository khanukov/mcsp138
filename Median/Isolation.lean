import Median.Hash
import Median
open Finset
namespace Median.Hash
variable {L k : Nat}

def solo (h : k ≤ L+1) (V : Finset (Vec L)) (x : Vec L) :=
  hits h x \ ((V.erase x).biUnion fun y => hits h x ∩ hits h y)

theorem soloSpec (h : k ≤ L+1) (V : Finset (Vec L)) (x : Vec L) (s : Seed L) :
    s ∈ solo h V x ↔ s ∈ hits h x ∧ ∀ y ∈ V, s ∈ hits h y → y = x := by
  simp only [solo,mem_sdiff,mem_biUnion,mem_erase,mem_inter]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro y hy t
    exact Classical.byContradiction fun ne => b ⟨y,⟨ne,hy⟩,a,t⟩
  · rintro ⟨a,b⟩
    exact ⟨a,fun ⟨y,⟨ne,hy⟩,_,t⟩ => ne (b y hy t)⟩

theorem perCode (h : k ≤ L+1) (V : Finset (Vec L)) (x : Vec L) :
    (2^k - V.card) * Fintype.card (Seed L) ≤ 2^k * 2^k * (solo h V x).card := by
  let D := (V.erase x).biUnion fun y => hits h x ∩ hits h y
  let q := 2^k
  let S := Fintype.card (Seed L)
  have bad : q*q*D.card ≤ V.card*S := by
    calc
      _ ≤ q*q * ∑ y ∈ V.erase x, (hits h x ∩ hits h y).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ _y ∈ V.erase x, S := by
        rw [mul_sum]
        exact sum_congr rfl fun y hy => pair h x y (mem_erase.mp hy).1.symm
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  have tot : q*S ≤ q*q*(solo h V x).card + q*q*D.card := by
    rw [← mul_add,show S = q*(hits h x).card from (marginal h x).symm,← mul_assoc]
    apply Nat.mul_le_mul_left
    unfold solo
    rw [card_sdiff]
    · unfold D; omega
    · intro s hs
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp hs
      exact (mem_inter.mp hy).1
  rw [Nat.sub_mul]
  exact Nat.sub_le_iff_le_add.mpr (tot.trans (Nat.add_le_add_left bad _))

def successful (h : k ≤ L+1) (V G : Finset (Vec L)) := G.biUnion (solo h V)

theorem mass (h : k ≤ L+1) (V G : Finset (Vec L)) (sub : G ⊆ V)
    (half : V.card ≤ 2*G.card) (lo : 2*V.card ≤ 2^k) (hi : 2^k ≤ 4*V.card) :
    3*Fintype.card (Seed L) ≤ 32*(successful h V G).card := by
  have dis : (G : Set (Vec L)).PairwiseDisjoint (solo h V) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro s a b
    exact ne <| ((soloSpec h V y s).mp b).2 x (sub hx) ((soloSpec h V x s).mp a).1
  have bound := sum_le_sum (s := G) fun x _ => perCode h V x
  rw [sum_const,smul_eq_mul,← mul_sum,← card_biUnion dis] at bound
  have ar := Nat.mul_le_mul_right (Fintype.card (Seed L)) (isolationArithmetic _ _ _ lo hi half)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:Nat)^k*2^k by positivity)
  unfold successful
  calc
    _ = _ := (show 2^k * 2^k * (3 * Fintype.card (Seed L)) =
        3*(2^k*2^k)*Fintype.card (Seed L) by ring)
    _ ≤ _ := ar
    _ = _ := (show 32*(G.card*(2^k-V.card))*Fintype.card (Seed L) =
        32*(G.card*((2^k-V.card)*Fintype.card (Seed L))) by ring)
    _ ≤ _ := Nat.mul_le_mul_left 32 bound
    _ = _ := by ring

theorem scale (m : Nat) (pos : 0 < m) (lim : m ≤ 2^L) :
    ∃ j ≤ L+1, 2*m ≤ 2^j ∧ 2^j ≤ 4*m := by
  induction L with
  | zero => exact ⟨1,by omega,by simp at lim; omega,by omega⟩
  | succ l ih =>
    by_cases a : m ≤ 2^l
    · obtain ⟨j,b,c,d⟩ := ih a
      exact ⟨j,by omega,c,d⟩
    rw [pow_succ] at lim
    exact ⟨l+2,le_rfl,by rw [pow_succ,pow_succ]; omega,by rw [pow_succ,pow_succ]; omega⟩

def pool (V : Finset (Vec L)) (s : Seed L) (i : Fin (L+2)) :=
  V.filter fun x => s ∈ hits (show i.val ≤ L+1 by omega) x

def deepest (V : Finset (Vec L)) (s : Seed L) : Fin (L+2) :=
  (univ.filter fun i => (pool V s i).Nonempty).sup id

theorem inherits (h : k ≤ L+1) (V : Finset (Vec L)) (x : Vec L)
    (hx : x ∈ V) (s : Seed L) (hs : s ∈ solo h V x) :
    pool V s (deepest V s) = {x} := by
  let i : Fin (L+2) := ⟨k,by omega⟩
  let D := univ.filter fun j => (pool V s j).Nonempty
  obtain ⟨a,b⟩ := (soloSpec h V x s).mp hs
  have mi : i ∈ D := mem_filter.mpr ⟨mem_univ _,x,mem_filter.mpr ⟨hx,a⟩⟩
  have le : i ≤ deepest V s := le_sup (f := id) mi
  have md : deepest V s ∈ D := by
    have eq : deepest V s = D.max' ⟨i,mi⟩ := by
      apply le_antisymm
      · apply Finset.sup_le; exact fun j hj => D.le_max' j hj
      · exact le_sup (f := id) (D.max'_mem _)
    rw [eq]
    exact D.max'_mem _
  have all : ∀ y ∈ pool V s (deepest V s), y = x := by
    intro y hy
    obtain ⟨m,t⟩ := mem_filter.mp hy
    exact b y m (nested _ h le y t)
  obtain ⟨z,hz⟩ := (mem_filter.mp md).2
  ext y
  rw [mem_singleton]
  exact ⟨all y,fun e => (show z = y from (all z hz).trans e.symm) ▸ hz⟩

def goodSeeds (V G : Finset (Vec L)) : Finset (Seed L) :=
  univ.filter fun s => ∃ x ∈ G, pool V s (deepest V s) = {x}

theorem probability (V G : Finset (Vec L)) (sub : G ⊆ V) (pos : V.Nonempty)
    (half : V.card ≤ 2*G.card) :
    3*2^(3*L+1) ≤ 32*(goodSeeds V G).card := by
  have lim : V.card ≤ 2^L := by
    simpa [Vec,Bit,Fintype.card_fun,ZMod.card] using V.card_le_univ
  obtain ⟨k,h,lo,hi⟩ := scale V.card (card_pos.mpr pos) lim
  rw [← bits]
  refine (mass h V G sub half lo hi).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro s hs
  obtain ⟨x,hx,e⟩ := mem_biUnion.mp hs
  exact mem_filter.mpr ⟨mem_univ _,x,hx,inherits h V x (sub hx) s e⟩
end Median.Hash
