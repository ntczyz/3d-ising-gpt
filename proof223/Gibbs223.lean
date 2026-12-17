import Quad223
set_option autoImplicit false
namespace Field223
open Finset Real
noncomputable section
variable {V : Type}

def spin (s : V→Bool) (i : V) : ℝ := if s i then 1 else -1
def energy (S : Finset V) (J : V→V→ℝ) (h : V→ℝ) (s : V→Bool) :=
  ∑ i∈S,spin s i*(h i+∑j∈S,J i j*spin s j)
def linear (S : Finset V) (c : V→ℝ) (s : V→Bool) := ∑i∈S,c i*spin s i
def weight (S : Finset V) (J : V→V→ℝ) (h : V→ℝ) (s : V→Bool) :=
  exp (energy S J h s)
def pin (J : V→V→ℝ) (h : V→ℝ) (i : V) (x : ℝ) := fun j=>h j+x*(J i j+J j i)

variable {S : Finset V} {J : V→V→ℝ} {h c : V→ℝ}
theorem spinSq (s : V→Bool) (i : V) : spin s i * spin s i = 1 := by
  unfold spin
  cases s i <;> norm_num

theorem linearAgree (c d : V→ℝ) (f : ∀j∈S,c j=d j) (s : V→Bool) :
    linear S c s = linear S d s := by
  unfold linear
  exact sum_congr rfl fun i k=>by rw [f i k]

theorem weightAgree (J : V→V→ℝ) (h g : V→ℝ) (f : ∀j∈S,h j=g j) :
    weight S J h= weight S J g := by
  funext s
  unfold weight energy
  exact congrArg exp (sum_congr rfl fun i k=>by rw [f i k])

variable [Fintype V] [DecidableEq V]
def partition (S : Finset V) (J : V→V→ℝ) (h : V→ℝ) :=
  ∑s : V→Bool,weight S J h s
def raw (S : Finset V) (J : V→V→ℝ) (h c : V→ℝ) (F : ℝ→ℝ) :=
  ∑s : V→Bool,weight S J h s * F (linear S c s)
def mean (S : Finset V) (J : V→V→ℝ) (h c : V→ℝ) :=
  raw S J h c id/partition S J h
def variance (S : Finset V) (J : V→V→ℝ) (h c : V→ℝ) :=
  raw S J h c (fun x=>x^2)/partition S J h-(mean S J h c)^2

theorem partitionPos (S : Finset V) (J : V→V→ℝ) (h : V→ℝ) : 0<partition S J h :=
  sum_pos (fun _ _=>exp_pos _) univ_nonempty

theorem lawAgree (J : V→V→ℝ) (h g c d : V→ℝ) (f : ∀j∈S,h j=g j) (e : ∀j∈S,c j=d j) :
    partition S J h=partition S J g ∧ mean S J h c=mean S J g d ∧
    variance S J h c=variance S J g d := by
  simp only [variance,mean,raw,partition,weightAgree J h g f,linearAgree c d e,and_self]

theorem weightedOne : raw S J h c (fun _=>1)=partition S J h := by
  simp only [partition,raw,mul_one]

theorem weightedShift (x : ℝ) : raw S J h c (fun z=>z+x)=
    partition S J h * (mean S J h c+x) := by
  rw [mean,mul_add,mul_div_cancel₀ _ (partitionPos _ _ _).ne']
  simp only [raw,mul_add,sum_add_distrib,←sum_mul,partition,id_eq]

theorem weightedSquare (x : ℝ) : raw S J h c (fun z=>(z+x)^2)=
    partition S J h*(variance S J h c+(mean S J h c + x)^2) := by
  have p := (partitionPos S J h).ne'
  have e : raw S J h c (fun z=>(z+x)^2)=raw S J h c (fun z=>z^2)+
      raw S J h c id*(2*x)+partition S J h*x^2 := by
    simp only [raw,partition,sum_mul,←sum_add_distrib,id_eq]
    exact sum_congr rfl fun _ _=>by ring
  rw [e,variance,add_sq,mean]
  field_simp
  ring

#print axioms spinSq
#print axioms linearAgree
#print axioms weightAgree
#print axioms partitionPos
#print axioms lawAgree
#print axioms weightedOne
#print axioms weightedShift
#print axioms weightedSquare
end
end Field223
