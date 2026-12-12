import Gate167Both
open Gate165 Grid165 Grid166 Vacuum166 Hyper167 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Grid167

def boltz (K : ℝ) (u : State Port) := energyWeight K u cubeEdges

theorem boltz_pos (K : ℝ) (u : State Port) : 0 < boltz K u := by
  suffices e : ∀ es : List (Port × Port),0 < energyWeight K u es from e _
  intro es
  induction es with
  | nil => exact zero_lt_one
  | cons p es ih => exact mul_pos (exp_pos _) ih

theorem phase_average (f : Cube) (r : Tag) :
    ∑ a : Shift,f (code (r,a))=both all (both fz (both fy (both fx f))) (mask r) := by
  simp only [Shift,Fintype.sum_prod_type,code,dual,mask]

theorem response_one (K : ℝ) (x : State Port) (r : Tag) :
    (∑ a : Shift,chi (code (r,a)) x * boltz K (code (r,a))) =
      16 * (entry K (tag x) r * chi (mask r) x) := by
  have e (y : State Port) :
      chi y x * boltz K y=cosh K^12 * test (tanh K) x y := by
    have w : cube (tanh K)=fromPairs (tanh K) := funext (two_sectors _)
    rw [boltz,cube_physical,chi_sym,test,w,mul_left_comm]
  simp only [e,←mul_sum,phase_average]
  rw [←tag_weight,←from_amplitude]
  change cosh K ^ 12 * orbit (tanh K) x (mask r) = _
  rw [factor,amplitude,chi_sym (mask r) x]
  ring

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]
def body (K : ℝ) (p : Messages B) := ∏ b,boltz K (p b)
def term (K : ℝ) (L : Layout B V) (x : State V) (r : B → Tag) :=
  (∏ b,entry K (read L x b) (r b)) * channel mask L r x

theorem response_layer (K : ℝ) (L : Layout B V) (x : State V) (r : B → Tag) :
    (∑ h : B → Shift,boundary L (lift r h) x * body K (lift r h)) =
      16^Fintype.card B * term K L x r := by
  have p : (∏ b,∑ a : Shift,chi (code (r b,a)) (x ∘ L b) * boltz K (code (r b,a))) =
      ∑ h : B → Shift,boundary L (lift r h) x * body K (lift r h) := by
    rw [prod_univ_sum]
    refine sum_congr ?_ (fun h _ => ?_)
    · ext; simp
    · simp only [prod_mul_distrib,body,boundary,lift]
  rw [←p]
  simp only [response_one,prod_mul_distrib,prod_const,card_univ,term,read,channel,boundary,
    Function.comp_apply]

theorem dual_sum (K : ℝ) (L : Layout B V) (r : B → Tag)
    (w : Fintype.card V=4*Fintype.card B) :
    (∑ x : State V,term K L x r) = ∑ h ∈ matching L r,body K (lift r h) := by
  apply mul_left_cancel₀ (show (16:ℝ)^Fintype.card B≠0 by positivity)
  rw [mul_sum]
  simp only [←response_layer]
  rw [sum_comm,matching,sum_filter,mul_sum]
  refine sum_congr rfl (fun h _ => ?_)
  rw [←sum_mul,project,w,pow_mul,show (2:ℝ)^4=16 by norm_num]
  split <;> simp

#print axioms boltz_pos
#print axioms response_one
#print axioms response_layer
#print axioms dual_sum
end Grid167
