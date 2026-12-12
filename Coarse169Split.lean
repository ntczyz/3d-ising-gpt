import Coarse169Grid
import Coarse169Orbit
import Gate165Torus
open Gate165 Grid165 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Coarse169

abbrev Couplings (V : Type) := Axis → V → ℝ

variable {I J H : Type}
variable (e : Motion I J H) (K : Couplings (Site I J H))

def signEdge (q : State (Site I J H)) (i : Axis) (v : Site I J H) :=
  K i v * (spin (q v) * spin (q (advance e i v)))

def nextK (q : State (Site I J H)) (d : Bool) : Couplings (Cell I J H) :=
  fun i a => ∑ s : Side,signEdge e K q i (starts e i (d,a,s))

theorem spin_cancel (p r a b c : Bool) :
    spin (xor p (xor a c)) * spin (xor r (xor b c))=spin p*spin r*(spin a*spin b) := by
  simp only [spin_xor]
  calc
    _ = spin p*spin r*(spin a*spin b)*spin c^2 := by ring
    _ = _ := by rw [spin_sq,mul_one]

theorem single (q : State (Site I J H)) (h : Gauge (Cell I J H))
    (i : Axis) (d : Bool) (a : Cell I J H) (s : Side) :
    signEdge e K (act A (B e) q h) i (starts e i (d,a,s)) =
      signEdge e K q i (starts e i (d,a,s)) *
        (spin ((if d then h.1 else h.2) a) * spin ((if d then h.1 else h.2) (step e i a))) := by
  simp only [signEdge,act,changeA,changeB,startsOdd]
  cases d
  · simp only [Bool.false_eq_true,if_false,startsB]
    rw [Bool.xor_comm (h.1 _),Bool.xor_comm (h.1 _),spin_cancel]
    simp only [mul_assoc]
  · simp only [if_true,startsA]
    rw [spin_cancel]
    simp only [mul_assoc]

theorem gather (q : State (Site I J H)) (h : Gauge (Cell I J H))
    (i : Axis) (d : Bool) (a : Cell I J H) :
    (∏ s : Side,exp (signEdge e K (act A (B e) q h) i (starts e i (d,a,s)))) =
      weight (nextK e K q d i a) ((if d then h.1 else h.2) a)
        ((if d then h.1 else h.2) (step e i a)) := by
  simp only [single,←Real.exp_sum,←sum_mul,weight,nextK]

variable [Fintype I] [Fintype J] [Fintype H]
def fine (q : State (Site I J H)) (i : Axis) :=
  ∏ v,exp (signEdge e K q i v)
def coarse (e : Motion I J H) (Jc : Couplings (Cell I J H)) (u : State (Cell I J H)) (i : Axis) :=
  ∏ a,weight (Jc i a) (u a) (u (step e i a))

theorem split_axis (q : State (Site I J H)) (h : Gauge (Cell I J H)) (i : Axis) :
    fine e K (act A (B e) q h) i =
      coarse e (nextK e K q true) h.1 i * coarse e (nextK e K q false) h.2 i := by
  rw [fine,prod_starts e i]
  simp only [gather,if_true,Bool.false_eq_true,if_false,coarse]

def xyz (p : Axis → ℝ) := p .x * p .y * p .z

theorem two_fields (q : State (Site I J H)) (h : Gauge (Cell I J H)) :
    xyz (fine e K (act A (B e) q h)) =
      xyz (coarse e (nextK e K q true) h.1) * xyz (coarse e (nextK e K q false) h.2) := by
  simp only [xyz,split_axis]
  ring

variable [DecidableEq I] [DecidableEq J] [DecidableEq H]
def coarseZ (e : Motion I J H) (Jc : Couplings (Cell I J H)) :=
  ∑ u,xyz (coarse e Jc u)
def fineZ := ∑ x,xyz (fine e K x)

theorem split_orbit (q : State (Site I J H)) :
    (∑ h,xyz (fine e K (act A (B e) q h))) =
    coarseZ e (nextK e K q true) * coarseZ e (nextK e K q false) := by
  rw [Fintype.sum_prod_type,coarseZ,coarseZ,sum_mul]
  simp only [two_fields,mul_sum]

def pairsum := ∑ s ∈ classes A (B e),
    coarseZ e (nextK e K (rep A (B e) s) true) *
    coarseZ e (nextK e K (rep A (B e) s) false)

theorem halve : ((neutral A (B e)).card:ℝ) * fineZ e K = pairsum e K := by
  rw [fineZ,regroup A (B e),pairsum]
  exact sum_congr rfl (fun s _ => split_orbit e K (rep A (B e) s))

theorem homogeneous (k : ℝ) :
    ((neutral A (B e)).card:ℝ) * Z e k = pairsum e (fun _ _ => k) := by
  exact halve e (fun _ _ => k)

#print axioms single
#print axioms gather
#print axioms split_axis
#print axioms split_orbit
#print axioms halve
#print axioms homogeneous
end Coarse169
