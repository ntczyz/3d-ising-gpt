import Feedback221
set_option autoImplicit false
namespace Interval221
open Set
variable {I : Type}

theorem rangeCube (S : ℝ→Prop) (c : ℝ) (p : 0<c) (q : c≤1/2)
    (h : rangeData S c) :
    ∃l u:ℝ,0≤l ∧ l<u ∧ u≤1 ∧
    ∀ E:(I→ℝ)→I→ℝ,perturbation E l u → small E →
    ∀n:ℕ,∀z:I→ℝ,cube (l+(u-l)/4) (u-(u-l)/4) z →
    ∃g:I→List ℝ, (∀i,(g i).length=n ∧ (∀a∈g i,S a ∧ a∈Icc (0:ℝ) (1/2))) ∧
      ∀w:I→ℝ,cube 0 1 w →
        let x := fun i=>run c (w i) (g i)
        near (x+E x) z (3*(1/2)^n) := by
  obtain ⟨l,u,a,b,d,f⟩ := h
  refine ⟨l,u,a,b,d,?_⟩
  intro E pe s n z hz
  obtain ⟨x,hx,j⟩ := inverse E l u a b d pe s z hz n
  choose g len read using (fun i=>f n (x i) (hx i))
  refine ⟨g,fun i=>⟨len i,(read i).1⟩,?_⟩
  intro w hw
  let y := fun i=>run c (w i) (g i)
  have unit : cube 0 1 y :=
    fun i=>forward _ p q _ _ (hw i) (fun k t=>((read i).1 k t).2)
  have good : near y x ((1/2)^n) := by
    intro i
    exact le_trans ((read i).2 (w i) (hw i)) (pow_le_pow_left p.le q n)
  have close := quantize E s y x unit (iterates l u x hx a d) _ good
  have r := near_join _ _ _ _ _ close j
  change near (y+E y) z (3*(1/2)^n)
  intro i
  exact le_trans (r i) (by linarith [show (0:ℝ)≤(1/2)^n by positivity])

#print axioms rangeCube
end Interval221
