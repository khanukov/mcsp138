import Median.Main
namespace Median.Packing
open Hash Circuit

def same {L : ℕ} (x y : Vec L) (stop : ℕ) := ∀ i : Fin L, i.val < stop → x i = y i

theorem copyField {L : ℕ} {x y : Vec L} {stop : ℕ} (h : same x y stop)
    (p w : ℕ) (le : p+w ≤ stop) : Circuit.read y p w = Circuit.read x p w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Circuit.read,Circuit.read,ih (by omega)]
    split
    next b => rw [h ⟨p+w,b⟩ (by simp; omega)]
    rfl

theorem field {L : ℕ} (x : Vec L) (p w t : ℕ) (space : p+w ≤ L) (fit : t < 2^w) :
    ∃ y : Vec L, same x y p ∧ Circuit.read y p w = t := by
  induction w generalizing t with
  | zero =>
    simp at fit
    exact ⟨x,fun _ _ => rfl,by simp [Circuit.read,fit]⟩
  | succ w ih =>
    rw [pow_succ] at fit
    obtain ⟨y,e,a⟩ := ih (t/2) (by omega) (by omega)
    let z : Vec L := fun i => if i.val = p+w then (t : Bit) else y i
    have b : same y z (p+w) := fun i h => by simp [z,h.ne]
    refine ⟨z,fun i h => (e i h).trans (b i (by omega)),?_⟩
    rw [Circuit.read,copyField b p w le_rfl,a,dif_pos (by omega)]
    simpa [z,Bit,ZMod.val_natCast] using Nat.div_add_mod t 2

def Fits (w : ℕ) (g : Slot) := g.op < 4 ∧ g.a < 2^w ∧ g.b < 2^w

theorem extendSlot (n s i : ℕ) (hi : i < s) (x : Code n s) (g : Slot)
    (fit : Fits (width n s) g) :
    ∃ y : Code n s, same x y (2*width n s+i*(2+2*width n s)) ∧ slot n s y i = g := by
  let w := width n s
  let p := 2*w+i*(2+2*w)
  have lim : p+2+w+w ≤ size n s := by
    have h := Nat.mul_le_mul_right (2+2*w) hi
    unfold p size
    rw [Nat.succ_mul] at h
    unfold w at *
    omega
  obtain ⟨a,ea,ra⟩ := field x p 2 g.op (by omega) fit.1
  obtain ⟨b,eb,rb⟩ := field a (p+2) w g.a (by omega) fit.2.1
  obtain ⟨c,ec,rc⟩ := field b (p+2+w) w g.b lim fit.2.2
  refine ⟨c,fun j h => (ea j h).trans ((eb j (by change j.val < p at h; omega)).trans
    (ec j (by change j.val < p at h; omega))),?_⟩
  change (⟨Circuit.read c p 2,Circuit.read c (p+2) w,Circuit.read c (p+2+w) w⟩ : Slot) = g
  rw [rc,copyField ec _ w le_rfl,copyField ec p 2 (by omega),copyField eb p 2 le_rfl,ra,rb]

theorem pack (n s count' out' : ℕ) (g : ℕ → Slot)
    (hc : count' ≤ s) (ho : out' < 2+n+count') (hs : ∀ i < s, Fits (width n s) (g i)) :
    ∃ x : Code n s, count n s x = count' ∧ out n s x = out' ∧ ∀ i < s, slot n s x i = g i := by
  let w := width n s
  have h := fits n s
  change n+s+1 < 2^w at h
  have lim : 2*w ≤ size n s := Nat.le_add_right _ _
  obtain ⟨a,_,ra⟩ := field (0 : Code n s) 0 w count' (by omega) (by omega)
  obtain ⟨b,eb,rb⟩ := field a w w out' (by omega) (by omega)
  suffices step : ∀ k ≤ s, ∃ x : Code n s, count n s x = count' ∧ out n s x = out' ∧
      ∀ i < k, slot n s x i = g i from step _ le_rfl
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨b,(copyField eb 0 w (by omega)).trans ra,rb,fun _ hi => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨x,c,o,prev⟩ := ih (by omega)
    obtain ⟨y,e,t⟩ := extendSlot n s k hk x (g k) (hs k hk)
    refine ⟨y,(copyField e 0 _ (by omega)).trans c,(copyField e _ _ (by omega)).trans o,?_⟩
    intro j hj
    by_cases eq : j=k
    · exact eq ▸ t
    rw [← prev j (by omega)]
    have z := Nat.mul_le_mul_right (2+2*width n s) (show j+1 ≤ k by omega)
    rw [Nat.succ_mul] at z
    unfold slot
    let p := 2*width n s+j*(2+2*width n s)
    have f1 := copyField e p 2 (by unfold p; omega)
    have f2 := copyField e (p+2) (width n s) (by unfold p; omega)
    have f3 := copyField e (p+2+width n s) (width n s) (by unfold p; omega)
    unfold p at f1 f2 f3
    simp only [f1,f2,f3]
end Median.Packing
