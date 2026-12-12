import Gate165Network
import Gate165Physical
open Gate165 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Hex168

-- The two values of a physical spin at the ends of a selected bond.
def endpoint (c f g t : Bool) := xor c (xor f (xor g t))

theorem bond_factor (c f₀ f₁ g₀ g₁ t₀ t₁ : Bool) :
    spin (endpoint c f₀ g₀ t₀) * spin (endpoint c f₁ g₁ t₁) =
      spin (xor t₀ t₁) * (spin (xor f₀ f₁) * spin (xor g₀ g₁)) := by
  simp only [endpoint,spin_xor]
  calc
    _ = spin c ^ 2 * (spin t₀ * spin t₁ * (spin f₀ * spin f₁ * (spin g₀ * spin g₁))) := by ring
    _ = _ := by rw [spin_sq,one_mul]

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
def line (f : I → J → Bool) (e : I → I) (i : I) :=
  ∑ j,spin (xor (f i j) (f (e i) j))

def sample (f : I → J → Bool) (g : I → H → Bool) (e : I → I)
    (c : I → J → H → Bool) (a t : I → Bool) (i : I) (j : J) (k : H) :=
  spin (endpoint (c i j k) (f i j) (g i k) (a i)) *
  spin (endpoint (c i j k) (f (e i) j) (g (e i) k) (t i))

theorem slice (f : I → J → Bool) (g : I → H → Bool) (e : I → I)
    (c : I → J → H → Bool) (a t : I → Bool) (i : I) :
    (∑ j,∑ k,sample f g e c a t i j k)=spin (xor (a i) (t i)) * (line f e i * line g e i) := by
  simp only [sample,bond_factor,line,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem slice_weight (K : ℝ) (f : I → J → Bool) (g : I → H → Bool) (e : I → I)
    (c : I → J → H → Bool) (a t : I → Bool) :
    (∏ i,∏ j,∏ k,exp (4*K*sample f g e c a t i j k)) =
    exp (4*K*∑ i,spin (xor (a i) (t i)) * (line f e i * line g e i)) := by
  simp only [←Real.exp_sum,←mul_sum,slice]

-- A signed slice of any finite real rank, including nonzero syndromes.
theorem low_rank {D : Type} [Fintype D] (w : J → H → ℝ)
    (l : D → J → ℝ) (r : D → H → ℝ) (u : J → ℝ) (v : H → ℝ)
    (decomp : ∀ j k,w j k=∑ d,l d j * r d k) :
    (∑ j,∑ k,w j k * u j * v k)=∑ d,(∑ j,l d j*u j)*(∑ k,r d k*v k) := by
  simp only [decomp,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm,sum_comm (f:=fun d k => ∑ j,l d j*u j*(r d k*v k))]
  refine sum_congr rfl (fun k _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem mixed_diff (f : I → J → Bool) (i a : I) (j b : J)
    (p : I → Bool) (q : J → Bool) (c : Bool)
    (d : ∀ u v,xor (f u v) (xor (p u) (xor (q v) c))=false) :
    xor (f i j) (f a j) = xor (f i b) (f a b) := by
  have e (u : I) (v : J) : f u v=xor (p u) (xor (q v) c) := by
    have h := d u v
    cases s : f u v <;> cases t : xor (p u) (xor (q v) c) <;> simp [s,t] at h ⊢
  rw [e,e,e,e]
  cases p i <;> cases p a <;> cases q j <;> cases q b <;> cases c <;> rfl

#print axioms bond_factor
#print axioms slice_weight
#print axioms low_rank
#print axioms mixed_diff
end Hex168
