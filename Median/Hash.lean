import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi
open Finset
namespace Median.Hash
abbrev Bit := ZMod 2
abbrev Vec (n : Nat) := Fin n → Bit
abbrev Seed (L : Nat) := Vec (L+L) × Vec (L+1)
variable {L k : Nat}

def diag (i : Fin (L+1)) (j : Fin L) : Fin (L+L) :=
  ⟨i.val + (L-1-j.val), by omega⟩

def linear (d : Vec (L+L)) (z : Vec L) : Vec (L+1) :=
  fun i => ∑ j, d (diag i j) * z j

theorem subVec (d : Vec (L+L)) (x y : Vec L) :
    linear d (x-y) = linear d x - linear d y := by
  ext i
  simp [linear,mul_sub,sum_sub_distrib]

theorem addDiag (a b : Vec (L+L)) (x : Vec L) :
    linear (a+b) x = linear a x + linear b x := by
  ext i
  simp [linear,add_mul,sum_add_distrib]

theorem triangular (z : Vec L) (nz : z ≠ 0) (v : Vec (L+1)) :
    ∃ d, linear d z = v := by
  have ex : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  classical
  let s := univ.filter fun j => z j ≠ 0
  have sn : s.Nonempty := by simpa [s,Finset.Nonempty] using ex
  let j := s.min' sn
  have hj : z j ≠ 0 := (mem_filter.mp (s.min'_mem sn)).2
  have jlt := j.isLt
  have small (b : Fin L) (hb : b < j) : z b = 0 := by
    by_contra h
    exact (not_le.mpr hb) (s.min'_le b (by simp [s,h]))
  suffices aux : ∀ n ≤ L+1, ∃ d, ∀ i : Fin (L+1), i.val < n → linear d z i = v i by
    obtain ⟨d,h⟩ := aux (L+1) le_rfl
    exact ⟨d,funext fun i => h i i.isLt⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,fun _ h => by omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨d,hd⟩ := ih (by omega)
    let i : Fin (L+1) := ⟨n,by omega⟩
    let delta := (v i - linear d z i)
    let e : Vec (L+L) := fun t => if t = diag i j then delta else 0
    refine ⟨d+e,fun a ha => ?_⟩
    rw [addDiag,Pi.add_apply]
    by_cases h : a = i
    · subst a
      have he : linear e z i = delta * z j := by
        unfold linear
        rw [sum_eq_single j]
        · simp [e]
        · intro b _ hb
          have hne : diag i b ≠ diag i j := by
            intro eqd; have ee := congrArg Fin.val eqd; change i.val + (L-1-b.val) = i.val + (L-1-j.val) at ee
            omega
          simp [e,hne]
        · simp
      rw [he,(show ∀ t : Bit, t ≠ 0 → t = 1 by decide) _ hj,mul_one]
      unfold delta
      exact add_sub_cancel _ _
    · have lt : a.val < n := by have ne : a.val ≠ n := fun he => h (Fin.ext he); omega
      have he : linear e z a = 0 := by
        apply sum_eq_zero
        intro b _
        by_cases hb : b < j
        · simp [small b hb]
        have hne : diag a b ≠ diag i j := by
          intro eqd; have ee := congrArg Fin.val eqd; change a.val + (L-1-b.val) = n + (L-1-j.val) at ee
          omega
        simp [e,hne]
      rw [he,add_zero,hd a lt]

def output (s : Seed L) (x : Vec L) := linear s.1 x + s.2

def cut (h : k ≤ L+1) (s : Seed L) (x : Vec L) : Vec k :=
  fun i => output s x (Fin.castLE h i)

theorem addCut (h : k ≤ L+1) (s t : Seed L) (x : Vec L) :
    cut h (s+t) x = cut h s x + cut h t x := by
  funext i
  simp only [cut,output,Prod.fst_add,Prod.snd_add,addDiag,Pi.add_apply]
  ring

def extendVec (a : Vec k) : Vec (L+1) := fun i => if hi : i.val < k then a ⟨i,hi⟩ else 0

theorem joint (h : k ≤ L+1) (x y : Vec L) (ne : x ≠ y) (a b : Vec k) :
    ∃ s : Seed L, cut h s x = a ∧ cut h s y = b := by
  let A : Vec (L+1) := extendVec a
  let B : Vec (L+1) := extendVec b
  obtain ⟨d,e⟩ := triangular (x-y) (sub_ne_zero.mpr ne) (A-B)
  rw [subVec] at e
  have f : linear d y + (A-linear d x) = B := by
    rw [show linear d x = A - B + linear d y from (sub_eq_iff_eq_add.mp e)]
    funext i; simp only [Pi.add_apply,Pi.sub_apply]; ring
  refine ⟨(d,A-linear d x),?_,?_⟩
  · funext i
    simp [cut,output,add_sub_cancel,A,extendVec]
  · funext i
    unfold cut output
    change (linear d y + (A-linear d x)) _ = _
    rw [f]
    simp [B,extendVec]

theorem fibers {S T : Type} [AddCommGroup S] [AddCommGroup T] [Fintype S]
    [Fintype T] [DecidableEq T] (f : S → T) (plus : ∀ a b, f (a+b) = f a + f b)
    (onto : Function.Surjective f) :
    Fintype.card T * (univ.filter fun a => f a = 0).card = Fintype.card S := by
  have eq (y : T) : (univ.filter fun a => f a = y).card =
      (univ.filter fun a => f a = 0).card := by
    obtain ⟨d,rfl⟩ := onto y
    apply card_bij (fun a _ => a-d)
    · intro a ha
      have e := (mem_filter.mp ha).2
      have t := plus (a-d) d
      rw [sub_add_cancel,e] at t
      simp [show f (a-d) = 0 from add_right_cancel (t.symm.trans (zero_add _).symm)]
    · intro a _ b _ h
      exact sub_left_inj.mp h
    · intro b hb
      exact ⟨b+d,by simp [plus,(mem_filter.mp hb).2],add_sub_cancel_right _ _⟩
  have res := sum_card_fiberwise_eq_card_filter (univ : Finset S) univ f
  simpa [eq] using res

def hits (h : k ≤ L+1) (x : Vec L) : Finset (Seed L) :=
  univ.filter fun s => cut h s x = 0

theorem bits : Fintype.card (Seed L) = 2^(3*L+1) := by
  simp only [Seed,Vec,Bit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [← pow_add,show L+L+(L+1) = 3*L+1 by omega]

theorem marginal (h : k ≤ L+1) (x : Vec L) :
    2^k * (hits h x).card = Fintype.card (Seed L) := by
  have onto : Function.Surjective (fun s => cut h s x) := by
    intro y
    refine ⟨(0,extendVec y),?_⟩
    funext i
    simp [cut,output,linear,extendVec]
  have e := fibers _ (fun a b => addCut h a b x) onto
  simpa only [hits,Vec,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card] using e

theorem pair (h : k ≤ L+1) (x y : Vec L) (ne : x ≠ y) :
    2^k * 2^k * (hits h x ∩ hits h y).card = Fintype.card (Seed L) := by
  let f := fun s => (cut h s x,cut h s y)
  have onto : Function.Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨s,hx,hy⟩ := joint h x y ne u v
    exact ⟨s,Prod.ext hx hy⟩
  have e := fibers f (fun a b => Prod.ext (addCut h a b x) (addCut h a b y)) onto
  have eq : hits h x ∩ hits h y = univ.filter fun s => f s = 0 := by
    ext s
    simp [f,hits,Prod.ext_iff]
  rw [eq]
  simpa only [Vec,Bit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] using e

theorem nested {j : Nat} (h : k ≤ L+1) (g : j ≤ L+1) (le : j ≤ k)
    (x : Vec L) : hits h x ⊆ hits g x := by
  intro s hs
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  funext i
  exact congrFun (mem_filter.mp hs).2 (Fin.castLE le i)
end Median.Hash
