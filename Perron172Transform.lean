import Perron172Horizontal
open Gate165 Modes171 Finset Classical
open scoped BigOperators
noncomputable section
namespace Perron172
variable {I : Type} [Fintype I] [LinearOrder I]

def scale (I : Type) [Fintype I] := (2:ℝ)^Fintype.card I
def transfer (d v : Tensor I) (x y : State I) := d x * v (xorState x y) * d y
def fourier (d v : Tensor I) (i j : State I) :=
  ∑ k,walsh d (xorState i k)*walsh v k*walsh d (xorState k j)

theorem parseval (f g : Tensor I) :
    ∑ k,walsh f k*walsh g k=scale I*∑ x,f x*g x := by
  simp only [scale,walsh,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  have u := congrArg (fun z => g x*z) (Gate165.inverse f x)
  simp only [walsh,mul_sum] at u
  rw [mul_comm (f x) (g x),mul_left_comm (2 ^ Fintype.card I : ℝ),←u]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem reverse (f : Tensor I) (x : State I) :
    walsh (walsh f) x=scale I*f x := by
  rw [walsh,scale,←Gate165.inverse]
  exact sum_congr rfl (fun _ _ => by rw [chi_sym])

theorem conjugate (d v f : Tensor I) (i : State I) :
    act (fourier d v) (walsh f) i = scale I^2 * walsh (act (transfer d v) f) i := by
  let g := fun x => d x*f x
  have e : act (transfer d v) f=fun x => d x*conv v g x := by
    funext x
    simp only [act,transfer,conv,g,mul_sum,mul_assoc]
  rw [e,sq,mul_assoc,scale,mix]
  simp only [act,fourier,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  have u := mix d f k
  rw [transformed]
  calc
    _ = walsh d (xorState i k)*walsh v k*
        (∑ j,walsh d (xorState k j)*walsh f j) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [←u]; ring

theorem eigen_transform {d v f : Tensor I} {L : ℝ}
    (eig : ∀ i,act (transfer d v) f i=L*f i) (i : State I) :
    act (fourier d v) (walsh f) i = (scale I^2*L)*walsh f i := by
  rw [conjugate,walsh,walsh]
  simp only [eig,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem top_transform (d v : Tensor I) (L : ℝ)
    (h : top (transfer d v) L) : top (fourier d v) (scale I^2*L) := by
  have a (f : Tensor I) :
      form (fourier d v) (walsh f) ≤ scale I^2*L*∑ i,walsh f i^2 := by
    have s := mul_le_mul_of_nonneg_left (h f) (show 0≤scale I^2*scale I by unfold scale; positivity)
    simp only [form,conjugate,mul_left_comm (walsh f _) (scale I^2),←mul_sum,
      sq (walsh f _),parseval] 
    simp only [form,sq (f _)] at s
    convert s using 1 <;> ring
  intro g
  have e : ∃ f,walsh f=g := by
    refine ⟨fun x => walsh g x / scale I,?_⟩
    funext i
    have p : scale I≠0 := by unfold scale;positivity
    rw [walsh]
    simp only [←mul_div_assoc,←sum_div]
    change walsh (walsh g) i / scale I=g i
    rw [reverse,mul_div_cancel_left₀ _ p]
  obtain ⟨f,rfl⟩ := e
  exact a f

#print axioms parseval
#print axioms conjugate
#print axioms eigen_transform
#print axioms top_transform
end Perron172
