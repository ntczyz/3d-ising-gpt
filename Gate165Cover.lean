import Gate165Grid
open Finset Classical Real
open scoped BigOperators
noncomputable section
namespace Grid165
open Gate165 Axis
variable {I J H : Type}

def rim (j : Port) : Corner :=
  match j.val with
  | 0 => (false,false,false)
  | 1 => (true,false,false)
  | 2 => (true,true,false)
  | 3 => (false,true,false)
  | 4 => (false,true,true)
  | 5 => (true,true,true)
  | 6 => (true,false,true)
  | _ => (false,false,true)

def oriented (i : Axis) (j : Port) : Corner :=
  atFace i (rim j).2.2 ((rim j).1,(rim j).2.1)

def weight (K : ℝ) (u v : Bool) := exp (K*(spin u*spin v))

def four (K : ℝ) (f : State Corner) (i : Axis) :=
  ∏ s : Side,weight K (f (atFace i false s)) (f (atFace i true s))

def twelve (K : ℝ) (f : State Corner) := four K f x * four K f y * four K f z

theorem local_cover (i : Axis) (K : ℝ) (f : State Corner) :
    energyWeight K (f ∘ oriented i) cubeEdges = twelve K f := by
  have c (v w : Bool) : weight K v w=weight K w v := by rw [weight,weight,mul_comm (spin v)]
  cases i
  · change weight K (f (true,false,true)) (f (true,false,false)) * (
      weight K (f (false,false,false)) (f (false,false,true)) * (
      weight K (f (true,true,false)) (f (true,false,false)) * (
      weight K (f (true,true,true)) (f (true,true,false)) * (
      weight K (f (true,false,true)) (f (true,true,true)) * (
      weight K (f (false,true,true)) (f (false,false,true)) * (
      weight K (f (false,true,false)) (f (false,true,true)) * (
      weight K (f (false,false,false)) (f (false,true,false)) * (
      weight K (f (false,false,true)) (f (true,false,true)) * (
      weight K (f (false,true,true)) (f (true,true,true)) * (
      weight K (f (false,true,false)) (f (true,true,false)) * (
      weight K (f (false,false,false)) (f (true,false,false)) * (1)))))))))))) = _
    simp only [twelve,four,Fintype.prod_prod_type,Fintype.prod_bool,atFace,c,mul_one]
    ac_rfl
  · change weight K (f (false,true,true)) (f (false,true,false)) * (
      weight K (f (false,false,false)) (f (false,false,true)) * (
      weight K (f (true,true,false)) (f (false,true,false)) * (
      weight K (f (true,true,true)) (f (true,true,false)) * (
      weight K (f (false,true,true)) (f (true,true,true)) * (
      weight K (f (true,false,true)) (f (false,false,true)) * (
      weight K (f (true,false,false)) (f (true,false,true)) * (
      weight K (f (false,false,false)) (f (true,false,false)) * (
      weight K (f (false,false,true)) (f (false,true,true)) * (
      weight K (f (true,false,true)) (f (true,true,true)) * (
      weight K (f (true,false,false)) (f (true,true,false)) * (
      weight K (f (false,false,false)) (f (false,true,false)) * (1)))))))))))) = _
    simp only [twelve,four,Fintype.prod_prod_type,Fintype.prod_bool,atFace,c,mul_one]
    ac_rfl
  · change weight K (f (false,true,true)) (f (false,false,true)) * (
      weight K (f (false,false,false)) (f (false,true,false)) * (
      weight K (f (true,false,true)) (f (false,false,true)) * (
      weight K (f (true,true,true)) (f (true,false,true)) * (
      weight K (f (false,true,true)) (f (true,true,true)) * (
      weight K (f (true,true,false)) (f (false,true,false)) * (
      weight K (f (true,false,false)) (f (true,true,false)) * (
      weight K (f (false,false,false)) (f (true,false,false)) * (
      weight K (f (false,true,false)) (f (false,true,true)) * (
      weight K (f (true,true,false)) (f (true,true,true)) * (
      weight K (f (true,false,false)) (f (true,false,true)) * (
      weight K (f (false,false,false)) (f (false,false,true)) * (1)))))))))))) = _
    simp only [twelve,four,Fintype.prod_prod_type,Fintype.prod_bool,atFace,c,mul_one]
    ac_rfl

def layout (e : Motion I J H) (m : Block I J H → Axis) : Layout (Block I J H) (Site I J H) :=
  fun b => location e b ∘ oriented (m b)

variable [Fintype I] [Fintype J] [Fintype H]

def allBonds (e : Motion I J H) (K : ℝ) (f : State (Site I J H)) (i : Axis) :=
  ∏ v, weight K (f v) (f (advance e i v))

theorem axis_product (e : Motion I J H) (K : ℝ) (f : State (Site I J H)) (i : Axis) :
    allBonds e K f i = ∏ b,four K (f ∘ location e b) i := by
  rw [allBonds,←Equiv.prod_comp (origins e i),Fintype.prod_prod_type]
  refine prod_congr rfl (fun b _ => ?_)
  refine prod_congr rfl (fun s _ => ?_)
  change weight K _ (f (advance e i (location e b (atFace i false s)))) = _
  rw [adjacent]
  rfl

theorem coverage (e : Motion I J H) (K : ℝ) (f : State (Site I J H))
    (m : Block I J H → Axis) :
    allBonds e K f x * allBonds e K f y * allBonds e K f z =
      ∏ b,energyWeight K (f ∘ layout e m b) cubeEdges := by
  simp only [axis_product,←prod_mul_distrib]
  exact prod_congr rfl (fun b _ => (local_cover (m b) K (f ∘ location e b)).symm)

#print axioms local_cover
#print axioms coverage
end Grid165
