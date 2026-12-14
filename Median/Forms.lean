import Median.Prenex

namespace Median.Forms
open Encoding Prenex Hash Circuit Oracle
noncomputable section
variable (n s : ℕ) (st : State n s) (r : Coins n s) (j : depth n s)

def existence : Form2 := ⟨_,_,vector (size n s),addr n,fun x u => ok n s st x u = true⟩

def extension (p : Word) : Form2 :=
  ⟨_,_,vector (size n s),addr n,
    fun x u => hashOK n s r j x ∧ p <+: word x ∧ ok n s st x u = true⟩

def two : Form2 :=
  ⟨_,_,pair (vector (size n s)) (vector (size n s)),addr n,fun z u =>
    z.1 ≠ z.2 ∧ hashOK n s r j z.1 ∧ hashOK n s r j z.2 ∧
    ok n s st z.1 u = true ∧ ok n s st z.2 u = true⟩

theorem existenceSpec : nonemptyQ n s st ↔ holds2 (existence n s st) := Iff.rfl

theorem extensionSpec (p : Word) : Q2prefix n s st r j p ↔ holds2 (extension n s st r j p) := by
  constructor
  · rintro ⟨x,h,g,v⟩
    exact ⟨x,fun u => ⟨h,g,v u⟩⟩
  rintro ⟨x,f⟩
  exact ⟨x,(f (0 : Fin (2^n+1))).1,(f (0 : Fin (2^n+1))).2.1,fun u => (f u).2.2⟩

theorem twoSpec : Q2pair n s st r j ↔ holds2 (two n s st r j) := by
  constructor
  · rintro ⟨x,y,d,h,g,v⟩
    exact ⟨(x,y),fun u => ⟨d,h,g,v u⟩⟩
  rintro ⟨z,f⟩
  exact ⟨z.1,z.2,(f (0 : Fin (2^n+1))).1,(f (0 : Fin (2^n+1))).2.1,(f (0 : Fin (2^n+1))).2.2.1,fun u => (f u).2.2.2⟩

def threshold (m : ℕ) : Form3 :=
  let L := size n s
  ⟨_,_,_,first L,challenge L trivialBlock,reply L (addr n),
    fun a b c => 2^L < m ∨ test (fun x (_ : Unit) u => ok n s st x u = true) m a b c⟩

theorem thresholdSpec (m : ℕ) : Q3size n s st m ↔ holds3 (threshold n s st m) := by
  unfold Q3size
  rw [testSpec]
  constructor
  · rintro (big|⟨a,f⟩)
    · exact ⟨(first _).parse (fun _ => false),
        fun _ => ⟨(reply _ (addr n)).parse (fun _ => false),Or.inl big⟩⟩
    refine ⟨a,fun b => ?_⟩
    obtain ⟨c,q⟩ := f b
    exact ⟨c,Or.inr q⟩
  rintro ⟨a,f⟩
  apply or_iff_not_imp_left.mpr
  intro small
  refine ⟨a,fun b => ?_⟩
  obtain ⟨c,q⟩ := f b
  exact ⟨c,Or.resolve_left q small⟩

def selection (U : ℕ) (p : Word) : Form3 :=
  let L := size n s
  let ch := challenge L (shortAddr n)
  let rep := reply L (addr n)
  let M := (2*U+2)/3
  ⟨_,_,_,pair (vector L) (pair (first L) (first L)),pair (addr n) (pair ch ch),pair rep rep,
    fun a b c =>
      p <+: word a.1 ∧ ok n s st a.1 b.1 = true ∧
      test (compareRow (ok n s st) (table n s) a.1 true) M a.2.1 b.2.1 c.1 ∧
      test (compareRow (ok n s st) (table n s) a.1 false) M a.2.2 b.2.2 c.2⟩

theorem selectionSpec (U : ℕ) (p : Word) : Q3prefix n s st U p ↔ holds3 (selection n s st U p) := by
  letI : Nonempty (Fin (2^n)) := ⟨⟨0,by positivity⟩⟩
  unfold Q3prefix candidate
  simp_rw [testSpec]
  constructor
  · rintro ⟨x,h,v,⟨a,f⟩,⟨d,g⟩⟩
    refine ⟨(x,a,d),fun b => ?_⟩
    obtain ⟨c,hc⟩ := f b.2.1
    obtain ⟨e,he⟩ := g b.2.2
    exact ⟨(c,e),h,v _,hc,he⟩
  rintro ⟨a,f⟩
  let b := (challenge (size n s) (shortAddr n)).parse (fun _ => false)
  obtain ⟨_,h⟩ := f (0,b,b)
  refine ⟨a.1,h.1,?_,⟨a.2.1,?_⟩,⟨a.2.2,?_⟩⟩
  · intro u
    obtain ⟨_,v⟩ := f (u,b,b)
    exact v.2.1
  · intro k
    obtain ⟨c,v⟩ := f (0,k,b)
    exact ⟨c.1,v.2.2.1⟩
  · intro k
    obtain ⟨c,v⟩ := f (0,b,k)
    exact ⟨c.2,v.2.2.2⟩
end
end Median.Forms
