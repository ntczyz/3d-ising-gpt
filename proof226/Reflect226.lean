import Gram226
set_option autoImplicit false
namespace Infra226
open Finset Real
variable {I : Type*} [Fintype I]

theorem pairSymm (F : I→I→ℝ) (h : ∀i j,F i j=F j i) (f g : I→ℝ) :
    pair F f g=pair F g f := by
  unfold pair
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h j i,mul_comm (f j)]

theorem split (W : I→I→ℝ) (h : Pos W) (g : ∀i j, W i j = W j i) (a b : I→ℝ) :
    2*pair W a b≤pair W a a+pair W b b := by
  have y : pair W (fun i=>a i-b i) (fun i=>a i-b i)=
      pair W a a + pair W b b - pair W a b - pair W b a := by
    unfold pair
    simp only [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  linarith only [y, h (fun i=>a i-b i),pairSymm W g a b]

theorem plane {V : Type*} (S : Finset V) (x : V→I→ℝ) (K : V→ℝ) (v : ∀s,0≤K s)
    (f g : I→ℝ) :
    let W := fun i j=>exp (∑s∈S,-K s/2*(x s i-x s j)^2)
    2*pair W f g≤pair W f f+pair W g g := by
  dsimp only
  apply split _ (portGaussian S x K v)
  intro i j
  apply congrArg exp
  apply sum_congr rfl
  intro s _
  ring

theorem climb (F : I→ℝ) (d : I→ℕ) (B : ℝ) (h : ∀t,d t=0 → F t≤B)
    (s : ∀t,0<d t → ∃ l r,2*F t≤F l+F r ∧ d l+d r<2*d t) : ∀t,F t≤B := by
  classical
  intro t
  obtain ⟨a,_,mx⟩ := exists_max_image univ F ⟨t,mem_univ _⟩
  let E := univ.filter (fun i=>F i=F a)
  have e : E.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨b,k,mn⟩ := exists_min_image E d e
  have q : F b=F a := (mem_filter.mp k).2
  by_cases w : d b=0
  · exact (mx t (mem_univ _)).trans (q ▸ h b w)
  obtain ⟨l,r,u,v⟩ := s b (Nat.pos_of_ne_zero w)
  have pl := mx l (mem_univ _)
  have pr := mx r (mem_univ _)
  have cl := mn l (mem_filter.mpr ⟨mem_univ _,by linarith only [pl,pr,u,q]⟩)
  have cr := mn r (mem_filter.mpr ⟨mem_univ _,by linarith only [pl,pr,u,q]⟩)
  omega

#print axioms pairSymm
#print axioms split
#print axioms plane
#print axioms climb
end Infra226
