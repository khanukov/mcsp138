import Median.Gap
namespace Median.Hash
open Finset
open scoped Classical
variable {n : Nat} {W U : Type}
-- Finite witness and challenge types will be instantiated with address vectors.
noncomputable def domain (R : Vec n → W → U → Prop) :=
  univ.filter fun x => ∃ w, ∀ u, R x w u

theorem domainMem (R : Vec n → W → U → Prop) (x : Vec n) :
    x ∈ domain R ↔ ∃ w, ∀ u, R x w u := by simp [domain]

def rejectsCollision {k} (h : k ≤ n+1) (H : Fin (n+1) → Seed n)
    (R : Vec n → W → U → Prop) :=
  ∀ (x : Vec n) (a : W) (Y : Fin (n+1) → Vec n) (b : Fin (n+1) → W),
    ∃ (i : Fin (n+1)) (u : U),
      ¬ R x a u ∨ ¬ R (Y i) (b i) u ∨ x = Y i ∨ cut h (H i) x ≠ cut h (H i) (Y i)

theorem normalCover [Nonempty U] {k} (h : k ≤ n+1) (H : Fin (n+1) → Seed n)
    (R : Vec n → W → U → Prop) :
    covers h (domain R) H ↔ rejectsCollision h H R := by
  classical
  constructor
  · intro c x a Y b
    by_cases e : ∀ u, R x a u
    · obtain ⟨i,p⟩ := c x (by exact mem_filter.mpr ⟨mem_univ _,a,e⟩)
      by_cases d : ∀ u, R (Y i) (b i) u
      · obtain ⟨u⟩ := ‹Nonempty U›
        refine ⟨i,u,Or.inr (Or.inr ?_)⟩
        exact or_iff_not_imp_right.mpr fun z => p _ (mem_filter.mpr ⟨mem_univ _,b i,d⟩)
          (Classical.byContradiction z)
      obtain ⟨u,hu⟩ := not_forall.mp d
      exact ⟨i,u,Or.inr (Or.inl hu)⟩
    obtain ⟨u,hu⟩ := not_forall.mp e
    exact ⟨0,u,Or.inl hu⟩
  intro r x hx
  obtain ⟨a,ha⟩ := (mem_filter.mp hx).2
  by_contra! bad
  have all (i : Fin (n+1)) : ∃ y b, (∀ u, R y b u) ∧ x ≠ y ∧
      cut h (H i) x = cut h (H i) y := by
    obtain ⟨y,hy,eq,ne⟩ := bad i
    obtain ⟨b,hb⟩ := (mem_filter.mp hy).2
    exact ⟨y,b,hb,ne,eq⟩
  choose Y b hb using all
  obtain ⟨i,u,z⟩ := r x a Y b
  exact z.elim (fun m => m (ha u)) fun w => w.elim (fun m => m ((hb i).1 u))
    fun t => t.elim (hb i).2.1 (fun m => m (hb i).2.2)

def tensor (R : Vec n → W → U → Prop) (t : Nat)
    (x : Vec (t*n)) (w : Fin t → W) (u : Fin t × U) :=
  R ((flatten n t).symm x u.1) (w u.1) u.2

theorem tensorDomain (R : Vec n → W → U → Prop) (t : Nat) :
    domain (tensor R t) = tuples (domain R) t := by
  classical
  ext x
  simp only [domain,mem_filter,mem_univ,true_and,tuples,mem_image,Fintype.mem_piFinset]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨(flatten n t).symm x,fun i => ⟨w i,fun u => h (i,u)⟩,Equiv.apply_symm_apply _ _⟩
  rintro ⟨y,h,rfl⟩
  choose w hw using h
  exact ⟨w,fun u => by simpa [tensor] using hw u.1 u.2⟩

def levelThree (R : Vec n → W → U → Prop) (M : Nat) :=
  (∀ x w, ∃ u, ¬ R x w u) ∨
  ∃ k, ∃ h : k ≤ power n*n+1, (power n*n+1)*2^k < M^power n ∧
    ∃ H, rejectsCollision h H (tensor R (power n))

theorem levelSpec [Nonempty U] (R : Vec n → W → U → Prop) (M : Nat) :
    levelThree R M ↔ certificate (domain R) M := by
  have pos : 0 < power n := by unfold power; omega
  letI : Nonempty (Fin (power n)) := ⟨⟨0,pos⟩⟩
  unfold levelThree certificate
  have e : (∀ x w, ∃ u, ¬ R x w u) ↔ domain R = ∅ := by
    simp [domain,Finset.ext_iff]
  simp_rw [e,← normalCover,tensorDomain]

def compareRow {N : Nat} (ok : Vec n → Fin (N+1) → Bool)
    (f : Vec n → Table) (c : Vec n) (smaller : Bool)
    (x : Vec n) (i : Fin N) (u : Fin (N+1)) :=
  ok x u = true ∧ f x i = !smaller ∧ f c i = smaller ∧
    (u.val < i.val → f x u = f c u)

theorem compareSpec {N : Nat} (ok : Vec n → Fin (N+1) → Bool)
    (f : Vec n → Table) (c : Vec n) (smaller : Bool) (x : Vec n) :
    x ∈ domain (compareRow ok f c smaller) ↔
    (∀ u, ok x u = true) ∧ ∃ i < N, Agree (f x) (f c) i ∧ f x i = !smaller ∧ f c i = smaller := by
  rw [domainMem]
  constructor
  · rintro ⟨i,h⟩
    have a := h 0
    exact ⟨fun u => (h u).1,i,i.isLt,fun j hj => (h ⟨j,by omega⟩).2.2.2 hj,a.2.1,a.2.2.1⟩
  rintro ⟨a,i,b,g,e,d⟩
  exact ⟨⟨i,b⟩,fun u => ⟨a u,e,d,g u⟩⟩
end Median.Hash
