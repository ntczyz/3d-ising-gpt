import Gate166Filter
import Vacuum166Modes
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid166
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

inductive Face | whole | east | north | up
deriving DecidableEq

def shape : Face → State Port
  | .whole => Vacuum166.all
  | .east => Vacuum166.fx
  | .north => Vacuum166.fy
  | .up => Vacuum166.fz

def record (L : Layout B V) (i : B × Face) (x : State V) :=
  chi (shape i.2) (x ∘ L i.1)

theorem valid (L : Layout B V) : admissible (record L) := by
  intro i
  refine ⟨fun _ _ => chi_xor _ _ _,fun x h => ?_⟩
  have q : record L i x * record L i x=1 := sign_sq (occupied (x ∘ L i.1)) (shape i.2)
  simp [h] at q

theorem same (L : Layout B V) {z x : State V} (h : x ∈ fiber (record L) z)
    (b : B) (i : Face) :
    chi (x ∘ L b) (shape i)=chi (z ∘ L b) (shape i) := by
  rw [chi_sym,chi_sym (z ∘ L b)]
  exact (mem_filter.mp h).2 (b,i)

variable {T : Type} [Fintype T]
def harmonics (v : T → State Port) (w : B → T → ℝ) (b : B) (x : State Port) :=
  ∑ j,w b j * chi (v j) x

def channel (v : T → State Port) (L : Layout B V) (r : B → T) :=
  boundary L (v ∘ r)

theorem split_terms (L : Layout B V) (v : T → State Port) (w : B → T → ℝ) (x : State V) :
    (∏ b,harmonics v w b (x ∘ L b)) =
      ∑ r : B → T,(∏ b,w b (r b)) * channel v L r x := by
  simp only [harmonics]
  rw [prod_univ_sum]
  refine sum_congr ?_ (fun r _ => ?_)
  · ext; simp
  · simp only [channel,prod_mul_distrib,boundary,Function.comp_apply]

def survives (L : Layout B V) (v : T → State Port) (r : B → T) :=
  trivialOn (kernel (record L)) (channel v L r)

def kept (L : Layout B V) (v : T → State Port) (w : B → T → ℝ) (z : State V) :=
  ∑ r : B → T,if survives L v r then (∏ b,w b (r b)) * channel v L r z else 0

theorem project_terms (L : Layout B V) (v : T → State Port) (w : B → T → ℝ) (z : State V) :
    (∑ x ∈ fiber (record L) z,∏ b,harmonics v w b (x ∘ L b)) =
      kept L v w z * ((kernel (record L)).card : ℝ) := by
  simp only [split_terms,kept]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl (fun r _ => ?_)
  have d : hom (channel v L r) := boundary_mul L (v ∘ r)
  rw [←mul_sum,coset (valid L) d]
  unfold survives
  split <;> simp [mul_assoc]

#print axioms valid
#print axioms split_terms
#print axioms project_terms
end Grid166
