import Gate166Adaptive
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid166
variable {I V : Type} [Fintype V] [DecidableEq V]

def hom (f : State V → ℝ) := ∀ x y,f (xorState x y)=f x*f y
def admissible (a : I → State V → ℝ) := ∀ i,hom (a i) ∧ ∀ x,a i x ≠ 0
def kernel (a : I → State V → ℝ) := univ.filter (fun x => ∀ i,a i x=1)
def fiber (a : I → State V → ℝ) (z : State V) := univ.filter (fun x => ∀ i,a i x=a i z)
def trivialOn (s : Finset (State V)) (f : State V → ℝ) := ∀ x ∈ s,f x=1

theorem undo (u x : State V) : xorState u (xorState u x)=x := by
  funext i
  simp only [xorState]
  cases u i <;> cases x i <;> rfl

theorem shift_fiber {a : I → State V → ℝ} (h : admissible a) (z x : State V) :
    xorState z x ∈ fiber a z ↔ x ∈ kernel a := by
  simp only [kernel,fiber,mem_filter,mem_univ,true_and]
  refine forall_congr' (fun i => ?_)
  rw [(h i).1 z x]
  constructor
  · intro j
    apply mul_left_cancel₀ ((h i).2 z)
    rw [mul_one,j]
  · intro j
    rw [j,mul_one]

theorem fiber_sum {a : I → State V → ℝ} (h : admissible a) (z : State V) (w : State V → ℝ) :
    (∑ x ∈ fiber a z,w x)=∑ x ∈ kernel a,w (xorState z x) := by
  apply sum_bij' (fun x _ => xorState z x) (fun x _ => xorState z x)
  · intro x hx
    rw [←shift_fiber h z,undo];exact hx
  · exact fun x => (shift_fiber h z x).mpr
  all_goals intros;rw [undo]

theorem neutral_mul {a : I → State V → ℝ} (h : admissible a) {x y : State V}
    (u : x∈kernel a) (v : y∈kernel a) : xorState x y∈kernel a := by
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  rw [(h i).1,(mem_filter.mp u).2,(mem_filter.mp v).2,one_mul]

theorem eliminate {a : I → State V → ℝ} (h : admissible a)
    {f : State V → ℝ} (g : hom f) :
    (∑ x ∈ kernel a,f x) = if trivialOn (kernel a) f then ((kernel a).card:ℝ) else 0 := by
  split
  · rename_i w
    rw [sum_congr rfl (g:=fun _ => 1) (fun x r => w x r),sum_const,nsmul_eq_mul,mul_one]
  · rename_i w
    unfold trivialOn at w
    push_neg at w
    obtain ⟨b,u,v⟩ := w
    have q : (∑ x ∈ kernel a,f (xorState b x))=∑ x ∈ kernel a,f x := by
      apply sum_bij' (fun x _ => xorState b x) (fun x _ => xorState b x)
      · exact fun _ => neutral_mul h u
      · exact fun _ => neutral_mul h u
      all_goals intros; simp only [undo]
    unfold hom at g
    simp only [g,←mul_sum] at q
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr v)
    rw [sub_mul,one_mul,sub_eq_zero];exact q

theorem coset {a : I → State V → ℝ} (h : admissible a)
    {f : State V → ℝ} (g : hom f) (z : State V) :
    (∑ x ∈ fiber a z,f x) =
      if trivialOn (kernel a) f then f z * ((kernel a).card:ℝ) else 0 := by
  rw [fiber_sum h]
  have w := eliminate h g
  unfold hom at g
  simp only [g,←mul_sum,w,mul_ite,mul_zero]

#print axioms fiber_sum
#print axioms eliminate
#print axioms coset
end Grid166
