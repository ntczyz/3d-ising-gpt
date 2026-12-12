import Bridge156Points
open Finset Tile148 Pauli149 Bridge155 Corner156 Real
open scoped BigOperators Matrix
noncomputable section
namespace Bridge156
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "U" => Config I
abbrev Site (I : Type*) (n : ℕ) := Axis n × Axis n × I

def localProbe (A : Finset (Site I n)) (w : Site I n → Bool → ℝ) : Probe U n :=
  fun i j c => ∏ k, if (i,j,k)∈A then w (i,j,k) (c k) else 1

theorem local_score (A : Finset (Site I n)) (w : Site I n → Bool → ℝ) (p : Field U n) :
    score (localProbe A w) p = ∏ z∈A,w z (p z.1 z.2.1 z.2.2) := by
  calc
    _ = ∏ z : Site I n, if z∈A then w z (p z.1 z.2.1 z.2.2) else 1 := by
      simp only [score,localProbe,Fintype.prod_prod_type]
    _ = _ := by rw [←prod_filter]; simp

theorem read_local (K : ℝ) (F : Finset (I×I)) (A : Finset (Site I n))
    (w : Site I n → Bool → ℝ) :
    (∑ p : Field U n, (∏ z∈A,w z (p z.1 z.2.1 z.2.2)) *
      lattice (within K F) (across K) p) / (∑ p : Field U n,lattice (within K F) (across K) p) =
    (∑ c,markedMass (tanh K) F (localProbe A w) c) / (∑ c,mass (tanh K) F n c) := by
  simpa only [local_score] using read_points K F (localProbe A w)

theorem moments (K : ℝ) (F : Finset (I×I)) (A : Finset (Site I n)) :
    (∑ p : Field U n, (∏ z∈A,spin (p z.1 z.2.1 z.2.2)) *
      lattice (within K F) (across K) p) / (∑ p : Field U n,lattice (within K F) (across K) p) =
    (∑ c,markedMass (tanh K) F (localProbe A (fun _ => spin)) c) /
      (∑ c,mass (tanh K) F n c) :=
  read_local K F A (fun _ => spin)

theorem indicator (A : Finset (Site I n)) (x : Site I n → Bool) (p : Field U n) :
    (∏ z∈A, if p z.1 z.2.1 z.2.2=x z then (1:ℝ) else 0) =
      if ∀ z∈A,p z.1 z.2.1 z.2.2=x z then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun z hz => if_pos (h z hz)
  · rename_i h
    push_neg at h
    obtain ⟨z,hz,d⟩ := h
    exact prod_eq_zero hz (if_neg d)

theorem cylinders (K : ℝ) (F : Finset (I×I)) (A : Finset (Site I n)) (x : Site I n → Bool) :
    (∑ p : Field U n, if ∀ z∈A,p z.1 z.2.1 z.2.2 = x z then
      lattice (within K F) (across K) p else 0) /
      (∑ p : Field U n,lattice (within K F) (across K) p) =
    (∑ c,markedMass (tanh K) F (localProbe A (fun z b => if b=x z then 1 else 0)) c) /
      (∑ c,mass (tanh K) F n c) := by
  simpa only [indicator,ite_mul,one_mul,zero_mul] using
    read_local K F A (fun z b => if b=x z then 1 else 0)

#print axioms read_local
#print axioms moments
#print axioms cylinders
end Bridge156
