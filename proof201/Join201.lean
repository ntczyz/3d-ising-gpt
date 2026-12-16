import Shell201
import Mirror201
import Modulus201
import Response201
namespace Join201
open Shell201 Response201 Finset Filter
open scoped BigOperators Topology
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (E : Finset I) (a b : I → V)

def deg (z : V) := ∑ e ∈ E,
  ((if z = a e then 1 else 0 : ℝ)+(if z = b e then 1 else 0 : ℝ))

theorem incidence (x : V) (K : ℝ) :
    squares E a b x K = ∑ z,deg E a b z*(pair E a b x z K)^2 := by
  simp only [deg,sum_mul]
  rw [sum_comm]
  simp [squares,add_mul,ite_mul,sum_add_distrib]

variable (φ : V → Site) (R : ℕ)
def Row (x : V) (K : ℝ) := ∃ f : Site → ℝ,
  Envelope (φ x) f ∧ ∀ z,(pair E a b x z K)^2 ≤ f (φ z)

theorem sum_embed (x : V) (K : ℝ) (h : Function.Injective φ) (hr : 1≤R)
    (hx : φ x ∈ ball (0,0,0) R) (box : ∀ z,φ z ∈ ball (0,0,0) (2*R-1))
    (g : Row E a b φ x K) :
    (∑ z,(pair E a b x z K)^2) ≤ 96*18^2*(R:ℝ) := by
  obtain ⟨f,hf,le⟩ := g
  have sub : univ.image φ ⊆ ball (0,0,0) (2*R-1) := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact box u
  calc
    _ ≤ ∑ z,f (φ z) := sum_le_sum fun z _ => le z
    _ = ∑ z ∈ univ.image φ,f z := (sum_image (fun _ _ _ _ eq => h eq)).symm
    _ ≤ ∑ z ∈ ball (0,0,0) (2*R-1),f z :=
      sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hf.1 z)
    _ ≤ _ := local_sum (φ x) f hf R hr hx

theorem thermal (x y : V) (s t : ℝ) (hs : 0≤s) (st : s<t)
    (h : Function.Injective φ) (hr : 1≤R)
    (hx : φ x ∈ ball (0,0,0) R) (hy : φ y ∈ ball (0,0,0) R)
    (box : ∀ z,φ z ∈ ball (0,0,0) (2*R-1)) (d : ∀ z,deg E a b z≤6)
    (g : ∀ K ∈ Set.Ioo s t,Row E a b φ x K ∧ Row E a b φ y K) :
    pair E a b x y t - pair E a b x y s ≤ 186624*R*(t-s) := by
  refine Modulus201.gap_parameters _ _ _ _ _ st (bond_derivative E a b x y) ?_
  intro K hk
  have bound (u : V) (hu : φ u ∈ ball (0,0,0) R) (e : Row E a b φ u K) :
      squares E a b u K ≤ 6*(96*18^2*(R:ℝ)) := by
    rw [incidence]
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_embed E a b φ R u K h hr hu box e)
        (by norm_num : (0:ℝ)≤6))
    rw [mul_sum]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (d z) (sq_nonneg _)
  linarith only [response E a b x y K (hs.trans hk.1.le),
    bound x hx (g K hk).1,bound y hy (g K hk).2]

theorem local_gap (x y : V) (s t X Y : ℝ) (hs : 0≤s) (st : s<t)
    (h : Function.Injective φ) (hr : 1≤R)
    (hx : φ x ∈ ball (0,0,0) R) (hy : φ y ∈ ball (0,0,0) R)
    (box : ∀ z,φ z ∈ ball (0,0,0) (2*R-1)) (d : ∀ z,deg E a b z≤6)
    (g : ∀ K ∈ Set.Ioo s t,Row E a b φ x K ∧ Row E a b φ y K)
    (lo : pair E a b x y s ≤ X)
    (u : ℕ → ℝ) (init : u R = pair E a b x y t)
    (up : ∀ L : ℕ,R≤L → u (2*L)-u L ≤ 54/(L:ℝ))
    (lim : Tendsto (fun j : ℕ => u (2^j*R)) atTop (𝓝 Y)) :
    Y-X ≤ 108/(R:ℝ)+186624*R*(t-s) := by
  have v := Mirror201.boxes u Y R hr up lim
  rw [init] at v
  linarith only [lo,v,thermal E a b φ R x y s t hs st h hr hx hy box d g]

#print axioms incidence
#print axioms sum_embed
#print axioms thermal
#print axioms local_gap
end
end Join201
