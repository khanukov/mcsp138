import Median.Encoding

namespace Median.Prenex
open Encoding Hash
noncomputable section
variable {L : ℕ} {W U : Type}

-- A selector bit chooses the empty-set proof or the powered cover proof.
abbrev D (L : ℕ) := power L * L
abbrev Bundle (L : ℕ) := Fin (D L+1) → Seed (D L)
abbrev First (L : ℕ) := Bool × Fin (D L+2) × Bundle L
abbrev Row (L : ℕ) (W : Type) := Vec (D L) × (Fin (power L) → W)
abbrev Challenge (L : ℕ) (W : Type) :=
  (Vec L × W) × Row L W × (Fin (D L+1) → Row L W)
abbrev Reply (L : ℕ) (U : Type) := U × Fin (D L+1) × Fin (power L) × U

def first (L : ℕ) : Layout (First L) :=
  pair flag (pair (index (D L+2) (D L+2) (by omega) (Nat.lt_two_pow_self.le))
    (repeatBlock (D L+1) (seed (D L))))

def challenge (L : ℕ) (w : Layout W) : Layout (Challenge L W) :=
  let row := pair (vector (D L)) (repeatBlock (power L) w)
  pair (pair (vector L) w) (pair row (repeatBlock (D L+1) row))

def reply (L : ℕ) (u : Layout U) : Layout (Reply L U) :=
  pair u (pair (index (D L+1) (D L+1) (by omega) Nat.lt_two_pow_self.le)
    (pair (index (power L) (power L) (by unfold power; omega) Nat.lt_two_pow_self.le) u))

def test (R : Vec L → W → U → Prop) (M : ℕ) (a : First L) (b : Challenge L W)
    (c : Reply L U) : Prop :=
  if a.1 then
    let i := c.2.1
    let x := b.2.1
    let y := b.2.2 i
    let k := a.2.1.val
    let h : k ≤ D L+1 := Nat.le_of_lt_succ a.2.1.isLt
    let T := tensor R (power L)
    (D L+1)*2^k < M^power L ∧
      (¬T x.1 x.2 c.2.2 ∨ ¬T y.1 y.2 c.2.2 ∨ x.1 = y.1 ∨
        cut h (a.2.2 i) x.1 ≠ cut h (a.2.2 i) y.1)
  else ¬ R b.1.1 b.1.2 c.1

theorem testSpec [Nonempty W] [Nonempty U] (R : Vec L → W → U → Prop) (M : ℕ) :
    levelThree R M ↔ ∃ a, ∀ b, ∃ c, test R M a b c := by
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨u⟩ := ‹Nonempty U›
  let j : Fin (power L) := ⟨0,by unfold power; omega⟩
  let r : Row L W := (0,fun _ => w)
  constructor
  · rintro (em|⟨k,h,bound,H,cover⟩)
    · refine ⟨(false,0,fun _ => (0,0)),fun b => ?_⟩
      obtain ⟨v,hv⟩ := em b.1.1 b.1.2
      exact ⟨(v,0,j,u),hv⟩
    refine ⟨(true,⟨k,Nat.lt_succ_of_le h⟩,H),fun b => ?_⟩
    obtain ⟨i,v,hv⟩ := cover b.2.1.1 b.2.1.2 (fun i => (b.2.2 i).1) (fun i => (b.2.2 i).2)
    refine ⟨(u,i,v),?_⟩
    simp only [test,if_true]
    exact ⟨bound,hv⟩
  rintro ⟨⟨flag,k,H⟩,f⟩
  cases flag
  · left
    intro x a
    obtain ⟨c,hc⟩ := f ((x,a),r,fun _ => r)
    exact ⟨c.1,hc⟩
  · right
    obtain ⟨z,hz⟩ := f ((0,w),r,fun _ => r)
    simp only [test,if_true] at hz
    refine ⟨k.val,Nat.le_of_lt_succ k.isLt,hz.1,H,?_⟩
    intro x a Y b
    obtain ⟨c,hc⟩ := f ((0,w),(x,a),fun i => (Y i,b i))
    simp only [test,if_true] at hc
    exact ⟨c.2.1,c.2.2,hc.2⟩
end
end Median.Prenex
