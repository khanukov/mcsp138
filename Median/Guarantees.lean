import Median.TapeIO
open Filter Topology

namespace Median.Guarantees
open Circuit Hash Oracle Input Executable TapeIO
open scoped Classical
noncomputable section

variable (n s : ℕ) (xs : Word)

theorem exact (h : xs.length = 2^n) :
    ∃ a k, deterministic n s (channel box3) xs = some (a,k) ∧ a ≠ none ∧
      correct n s (fun j => xs.getD j false) a ∧ k ≤ (2*size n s+1)*(3*size n s+1)+1 := by
  rw [faithful,detStream,if_pos h]
  exact ⟨_,_,rfl,mainDet _ _ _⟩

theorem malformed (rs : List (Coins n s)) (h : xs.length ≠ 2^n) :
    deterministic n s (channel box3) xs = none ∧
      Executable.random n s (channel box2) xs rs = none := by
  rw [faithful,faithful,detStream,randStream,if_neg h,if_neg h]
  exact ⟨rfl,rfl⟩

def outcome (rs : List (Coins n s)) :=
  (Executable.random n s (channel box2) xs rs).getD (none,0)

theorem same (h : xs.length = 2^n) (rs : List (Coins n s)) :
    outcome n s xs rs = machine n s (rebuildR n s) (fun j => xs.getD j false) none rs := by
  rw [outcome,faithful,randStream,if_pos h]
  rfl

theorem zeroError (h : xs.length = 2^n) (rs : List (Coins n s)) :
    ∃ a k, Executable.random n s (channel box2) xs rs = some (a,k) ∧
      correct n s (fun j => xs.getD j false) a := by
  rw [faithful,randStream,if_pos h]
  exact ⟨_,_,rfl,randCorrect _ _ _ _⟩

def timeouts (j : ℕ) :=
  ∑ u : Fin j → Coins n s, if (outcome n s xs (List.ofFn u)).1 = none then 1 else 0

def tail (j : ℕ) : ℝ := (timeouts n s xs j : ℝ) / tapes (size n s) j
def meanCalls (j : ℕ) : ℝ :=
  ((∑ u : Fin j → Coins n s, (outcome n s xs (List.ofFn u)).2 : ℕ) : ℝ) / tapes (size n s) j

theorem capped (h : xs.length = 2^n) :
    let j := 32*(3*size n s+1)
    3*timeouts n s xs j ≤ Fintype.card (Fin j → Coins n s) := by
  simp only [timeouts,same n s xs h]
  exact timeoutMCSP _ _ _

theorem lasVegas (h : xs.length = 2^n) :
    Tendsto (tail n s xs) atTop (𝓝 0) ∧
    ∃ E : ℝ, Tendsto (meanCalls n s xs) atTop (𝓝 E) ∧
      3*E ≤ (2*(size n s:ℝ)+3)*(32*(3*(size n s:ℝ)+1))+3 := by
  let t := fun j => xs.getD j false
  have a : tail n s xs = failure n s t := by
    funext j
    simp only [tail,timeouts,same n s xs h,Circuit.failure,t]
  have b : meanCalls n s xs = queryMean n s t := by
    funext j
    simp only [meanCalls,same n s xs h,queryMean,sumCalls,t]
  rw [a,b]
  exact (mainRandom _ _ _).2

end
end Median.Guarantees
