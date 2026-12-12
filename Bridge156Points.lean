import Bridge156Marks
import Bridge156Read
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156 Real
open scoped BigOperators Matrix
noncomputable section
namespace Bridge156
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

abbrev Probe (X : Type*) (n : ℕ) := Field (X → ℝ) n

def score (f : Probe X n) (p : Field X n) := ∏ i, ∏ j, f i j (p i j)

def part (f : Probe X n) (s t : Bool) : Mark X n :=
  fun u _ a =>
    (∏ i, (if s=t then f none (some (t,i)) else f (some (s,i)) none) (u i)) *
    ∏ i, ∏ j, f (some (s,i)) (some (t,j)) (a i j)

def sectors (f : Probe X n) :=
  observe (part f false false) (part f false true) (part f true true) (part f true false)

theorem site_decompose (f : Probe X n) (p : Field X n) :
    score f p = f none none (p none none) * sectors f p := by
  obtain ⟨⟨c,u,l,b,r,a,d,e,h⟩,rfl⟩ := (parts X n).surjective p
  change score f (join c u l b r a d e h) = f none none c *
    (part f false false u l a * part f false true l b h * part f true true b r e *
      part f true false r u d)
  rw [score,axis_pair_prod]
  simp only [join,part,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false]
  ring

def traceScore (D : X → ℝ) (V : X → X → ℝ) (c : X) (f : Probe X n) :=
  Matrix.trace (inserted D V c (part f false false) * reverseInserted D V c (part f false true) *
    inserted D V c (part f true true) * reverseInserted D V c (part f true false))

theorem fixed_score (D : X → ℝ) (V : X → X → ℝ) (c : X) (f : Probe X n) :
    marked D V c (score f) = f none none c * (D c * traceScore D V c f) := by
  rw [traceScore,←marked_trace,marked,marked,mul_sum]
  apply sum_congr rfl
  intro p _
  split
  · rename_i e
    rw [site_decompose,e,sectors,mul_left_comm]
  · rw [mul_zero]

theorem all_score (D : X → ℝ) (V : X → X → ℝ) (f : Probe X n) :
    (∑ p, score f p * lattice D V p) = ∑ c,f none none c * (D c * traceScore D V c f) := by
  simp only [←fixed_score,marked]
  rw [sum_comm (f:=fun c p => if p none none=c then lattice D V p * score f p else 0)]
  apply sum_congr rfl
  intro p _
  simp [mul_comm]

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

def markedMass (t : ℝ) (F : Finset (I×I)) (f : Probe U n) (c : U) :=
  f none none c * (plane t F c * traceScore (plane t F) (V t) c f)

theorem read_points (K : ℝ) (F : Finset (I×I)) (f : Probe U n) :
    (∑ p,score f p * lattice (within K F) (across K) p) /
      (∑ p : Field U n,lattice (within K F) (across K) p) =
    (∑ c,markedMass (tanh K) F f c) / (∑ c,mass (tanh K) F n c) := by
  have eq : (∑ p,score f p * lattice (within K F) (across K) p) =
      factor K F n * ∑ p,score f p * lattice (plane (tanh K) F) (V (tanh K)) p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [lattice_K,mul_left_comm]
  rw [eq,partition,mul_div_mul_left _ _ (factor_pos K F n).ne',all_score]
  rfl

#print axioms site_decompose
#print axioms all_score
#print axioms read_points
end Bridge156
