import Std
namespace Median
abbrev Table := Nat → Bool
def Agree (u v : Table) (a : Nat) := ∀ i, i < a → u i = v i
def Before (u v : Table) := ∃ i, Agree u v i ∧ u i = false ∧ v i = true

theorem asymmetric {u v} (h : Before u v) : ¬ Before v u := by
  obtain ⟨i,p,x,y⟩ := h
  rintro ⟨j,q,z,w⟩
  rcases Nat.lt_trichotomy i j with a|a|a
  · have := q i a
    simp_all
  · subst j
    simp_all
  · have := p j a
    simp_all

theorem replacement {c t : Table} {a : Nat} (h : Agree c t a) (d : Table) :
    Agree d t (a+1) ↔ Agree d c a ∧ d a = t a := by
  constructor
  · intro p
    exact ⟨fun i hi => (p i (by omega)).trans (h i hi).symm, p a (by omega)⟩
  · rintro ⟨p,q⟩ i hi
    by_cases e : i = a
    · exact e ▸ q
    exact (p i (by omega)).trans (h i (by omega))

theorem shrink {c t : Table} {a : Nat} (h : Agree c t a) (err : c a ≠ t a)
    (v : List Table) (keep : Table → Bool)
    (ok : ∀ d ∈ v, keep d = true → Agree d t (a+1))
    (bal : ∀ p : Table → Bool, ((∀ d ∈ v, p d = true → Before d c) ∨
       (∀ d ∈ v, p d = true → Before c d)) →
       4 * (v.filter p).length ≤ 3 * v.length) :
    4 * (v.filter keep).length ≤ 3 * v.length := by
  apply bal
  cases x : c a
  · right
    intro d hd e
    obtain ⟨q,r⟩ := (replacement h d).mp (ok d hd e)
    exact ⟨a,fun i hi => (q i hi).symm,x,by cases y : t a <;> simp_all⟩
  · left
    intro d hd e
    obtain ⟨q,r⟩ := (replacement h d).mp (ok d hd e)
    exact ⟨a,q,by cases y : t a <;> simp_all,x⟩

def Balanced (v : List Table) (c : Table) :=
  ∀ p : Table → Bool, ((∀ d ∈ v, p d = true → Before d c) ∨
       (∀ d ∈ v, p d = true → Before c d)) →
       4 * (v.filter p).length ≤ 3 * v.length

theorem pivot (l r : List Table) (c : Table)
    (hl : ∀ d ∈ l, ¬ Before c d) (hr : ∀ d ∈ r, ¬ Before d c)
    (a : l.length ≤ r.length + 1) (b : r.length ≤ l.length + 1) :
    Balanced (l ++ c :: r) c := by
  have ir : ¬ Before c c := fun e => asymmetric e e
  intro p hp
  have nc : p c ≠ true := by
    intro e
    rcases hp with h|h <;> exact ir (h c (by simp) e)
  simp only [List.filter_append,List.filter_cons,nc,Bool.false_eq_true,↓reduceIte,List.length_append,List.length_cons]
  rcases hp with h|h
  · have z : r.filter p = [] := List.filter_eq_nil_iff.mpr
      (fun d hd e => hr d hd (h d (by simp [hd]) e))
    rw [z,List.length_nil]
    have := List.length_filter_le p l
    omega
  · have z : l.filter p = [] := List.filter_eq_nil_iff.mpr
      (fun d hd e => hl d hd (h d (by simp [hd]) e))
    rw [z,List.length_nil]
    have := List.length_filter_le p r
    omega

-- A segment starts with the entire prefix class. Empty terminal classes cost zero selections.
inductive Run (t : Table) (N : Nat) : Nat → List Table → Option Table → Nat → Prop where
| reject (a) : Run t N a [] none 0
| finish {a v c} (mem : c ∈ v) (eq : Agree c t N) : Run t N a v (some c) 1
| change {a i v c out k} (mem : c ∈ v) (bal : Balanced v c)
    (lo : a ≤ i) (hi : i < N) (eq : Agree c t i) (bad : c i ≠ t i)
    (p : Table → Bool) (spec : ∀ d, p d = true ↔ Agree d c i ∧ d i = t i)
    (next : Run t N (i+1) (v.filter p) out k) : Run t N a v out (k+1)

theorem exactSearch {t N a v out k} (r : Run t N a v out k) :
    match out with
    | some c => c ∈ v ∧ Agree c t N
    | none => ∀ d ∈ v, ¬ Agree d t N := by
  induction r with
  | reject => simp
  | finish m e => exact ⟨m,e⟩
  | @change a i v c out k _ _ _ hi eq _ p spec _ ih =>
    cases out with
    | some d => exact ⟨(List.mem_filter.mp ih.1).1,ih.2⟩
    | none =>
      intro d m e
      exact ih d (List.mem_filter.mpr ⟨m,(spec d).mpr ((replacement eq d).mp
        (fun j hj => e j (by omega)))⟩) e

theorem peel {t N a v out k} (r : Run t N a v out k) (hk : 1 < k) :
    ∃ b w, Run t N b w out (k-1) ∧ 4*w.length ≤ 3*v.length := by
  cases r with
  | reject | finish => omega
  | change _ bal _ _ eq bad p spec next =>
    exact ⟨_,_,next,shrink eq bad _ p (fun d _ e => (replacement eq d).mpr ((spec d).mp e)) bal⟩

theorem budget {t N a v out k} (r : Run t N a v out k)
    (L : Nat) (b : v.length ≤ 2^L) : k ≤ 3*L+1 := by
  induction L generalizing a v k with
  | zero =>
    simp at b
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨_,w,s,e⟩ := peel r (by omega)
    have z : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    generalize hy : k-1 = y at s
    cases s with
    | reject => omega
    | finish m _ | change m _ _ _ _ _ _ _ _ => simp at m
  | succ L ih =>
    rw [Nat.pow_succ] at b
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨_,_,s,e⟩ := peel r (by omega)
    obtain ⟨_,_,s',e'⟩ := peel s (by omega)
    obtain ⟨_,_,s'',e''⟩ := peel s' (by omega)
    have := ih s'' (by omega)
    omega

theorem firstDiff (c t : Table) : ∀ n, ¬ Agree c t n → ∃ i < n, Agree c t i ∧ c i ≠ t i := by
    intro n
    induction n with
    | zero => exact fun h => False.elim (h (fun i hi => by omega))
    | succ n ih =>
      intro h
      by_cases g : Agree c t n
      · exact ⟨n,by omega,g,fun he => h (fun i hi => by
          by_cases u : i = n
          · exact u ▸ he
          exact g i (by omega))⟩
      obtain ⟨j,hj,f⟩ := ih g
      exact ⟨j,by omega,f⟩

theorem total (t : Table) (N : Nat)
    (choose : ∀ v : List Table, v ≠ [] → ∃ c ∈ v, Balanced v c)
    (a : Nat) (v : List Table) (inv : ∀ c ∈ v, Agree c t a) :
    ∃ out k, Run t N a v out k := by
  classical
  by_cases z : v = []
  · subst v
    exact ⟨_,_,.reject a⟩
  obtain ⟨c,m,b⟩ := choose v z
  by_cases e : Agree c t N
  · exact ⟨_,_,.finish m e⟩
  obtain ⟨i,hi,g,d⟩ := firstDiff c t N e
  have lo : a ≤ i := Nat.le_of_not_lt (fun h => d (inv c m i h))
  let p := fun u : Table => decide (Agree u c i ∧ u i = t i)
  have spec : ∀ u, p u = true ↔ Agree u c i ∧ u i = t i := by simp [p]
  obtain ⟨o,k,r⟩ := total t N choose (i+1) (v.filter p) (fun u hu =>
    (replacement g u).mpr ((spec u).mp (List.mem_filter.mp hu).2))
  exact ⟨o,k+1,.change m b lo hi g d p spec r⟩
termination_by N-a
decreasing_by omega

theorem transLE (a b c : Table) (x : ¬ Before b a) (y : ¬ Before c b) : ¬ Before c a := by
  rintro ⟨i,p,h,k⟩
  by_cases e : Agree b a i
  · cases u : b i
    · exact x ⟨i,e,u,k⟩
    exact y ⟨i,fun j hj => (p j hj).trans (e j hj).symm,h,u⟩
  obtain ⟨j,hj,g,d⟩ := firstDiff b a i e
  cases u : b j
  · exact x ⟨j,g,u,by cases w : a j <;> simp_all⟩
  exact y ⟨j,fun l hl => (p l (by omega)).trans (g l hl).symm,
    (p j hj).trans (by cases w : a j <;> simp_all),u⟩

theorem existsBalanced (v : List Table) (ne : v ≠ []) : ∃ c ∈ v, Balanced v c := by
  classical
  let le := fun a b : Table => decide (¬ Before b a)
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact transLE
  have tot : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    by_cases h : Before b a
    · exact Or.inr (asymmetric h)
    exact Or.inl h
  let w := v.mergeSort le
  have perm : w.Perm v := List.mergeSort_perm v le
  have sort : w.Pairwise (fun a b => ¬ Before b a) := by
    simpa [w,le] using List.sorted_mergeSort tr tot v
  let i := w.length / 2
  have pos : 0 < w.length := by rw [perm.length_eq]; exact List.length_pos_iff.mpr ne
  have hi : i < w.length := by unfold i; omega
  have de := List.take_append_drop i w
  rw [List.drop_eq_getElem_cons hi] at de
  rw [← de] at sort
  obtain ⟨_,right,cross⟩ := List.pairwise_append.mp sort
  have hh := pivot (w.take i) (w.drop (i+1)) w[i]
    (fun d hd => cross d hd _ (List.mem_cons_self)) (List.pairwise_cons.mp right).1
    (by rw [List.length_take,List.length_drop]; unfold i; omega)
    (by rw [List.length_take,List.length_drop]; unfold i; omega)
  rw [de] at hh
  refine ⟨w[i],perm.mem_iff.mp (List.getElem_mem hi),?_⟩
  intro p hp
  rw [← (perm.filter p).length_eq,← perm.length_eq]
  apply hh
  simpa only [perm.mem_iff] using hp

theorem start (t : Table) (N L : Nat) (v : List Table) (b : v.length ≤ 2^L) :
    ∃ out k, Run t N 0 v out k ∧ k ≤ 3*L+1 := by
  obtain ⟨o,k,r⟩ := total t N existsBalanced 0 v (fun _ _ _ h => by omega)
  exact ⟨o,k,r,budget r L b⟩
end Median

namespace Median
-- Aggregate mistakes over a complete binary continuation tree.
abbrev Predictor := List Bool → Bool
def mistakes (f : Predictor) (past : List Bool) : Nat → Nat
  | 0 => 0
  | h+1 =>
    mistakes f (false :: past) h + mistakes f (true :: past) h +
    (if f past then 2^h else 0) + (if f past then 0 else 2^h)

theorem fairTree (f : Predictor) (past : List Bool) (h : Nat) :
    2 * mistakes f past h = h * 2^h := by
  induction h generalizing past with
  | zero => simp [mistakes]
  | succ h ih =>
    have a := ih (false :: past)
    have b := ih (true :: past)
    rw [mistakes, Nat.pow_succ, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
    cases f past <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega

-- Scaled isolation estimate. G central codes, q buckets.
theorem isolationArithmetic (m q G : Nat) (lo : 2*m ≤ q)
    (hi : q ≤ 4*m) (good : m ≤ 2*G) :
    3*(q*q) ≤ 32*(G*(q-m)) := by
  have a := Nat.mul_le_mul_right (q-m) good
  rw [Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_right (3*q-4*m) hi
  rw [Nat.mul_assoc,Nat.mul_sub,Nat.mul_sub] at b
  have c := Nat.mul_le_mul_left m (show 4*m ≤ 3*q by omega)
  have d := Nat.mul_le_mul_left m (show m ≤ q by omega)
  rw [Nat.mul_sub] at a
  simp only [Nat.mul_left_comm q 3, Nat.mul_left_comm q 4,
    Nat.mul_left_comm m 3, Nat.mul_left_comm m 4, Nat.mul_comm q m] at b c
  omega
end Median
