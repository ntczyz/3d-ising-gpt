import Mesh224
set_option autoImplicit false
namespace Release224
open Finset Filter
open scoped Topology

variable {ι X : Type} {l : Filter ι} [l.NeBot] [AddCommGroup X]

theorem limiting (r s : ι→ℝ) (I h : ℝ) (u : Tendsto r l (𝓝 I))
    (v : Tendsto s l (𝓝 0)) (p : ∀i, 2*r i≤81*h+243*s i) : 2*I≤81*h := by
  have a : Tendsto (fun i=>2*r i) l (𝓝 (2*I)) := tendsto_const_nhds.mul u
  have b : Tendsto (fun i=>81*h+243*s i) l (𝓝 (81*h+243*0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul v)
  simpa using le_of_tendsto_of_tendsto a b (eventually_of_forall p)

theorem limitField (T : ι→Type) [∀i,Fintype (T i)] [∀i,DecidableEq (T i)]
    (J : ∀i,T i→T i→ℝ) (h g : ∀i,T i→ℝ) (f : ∀i,X→T i)
    (p : ∀i x y,0≤J i x y) (u : ∀i x, |g i x|≤h i x)
    (F G : X→ℝ) (b M : ℝ)
    (a : ∀x y,Tendsto (fun i=>cov univ (J i) (h i) (f i x) (f i y)) l (𝓝 (G (x-y)-M^2)))
    (c : ∀x y,Tendsto (fun i=>cov univ (J i) (g i) (f i x) (f i y)) l (𝓝 (F (x-y)-b^2)))
    (z : G 0=F 0) (s : ∀x,G (-x)-F (-x)=G x-F x) :
    Stationary (fun x=>G x-F x) (M^2-b^2) := by
  refine ⟨?_,sub_eq_zero.mpr z,s⟩
  apply close _ _ (l:=l) (fun i=>finite univ (J i) (h i) (g i)
    (p i) (fun x _=>u i x) (f i) (fun x=>mem_univ _))
  intro x y
  have t := (c x y).sub (a x y)
  rw [show M^2-b^2-(G (x-y)-F (x-y))=(F (x-y)-b^2)-(G (x-y)-M^2) by ring]
  exact t

#print axioms limiting
#print axioms limitField
end Release224
