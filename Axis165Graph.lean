import Corner160Pair
open Fold160 Tile148 Finset Classical
open scoped BigOperators symmDiff
noncomputable section
namespace Axis165
variable {V E : Type} [Fintype V] [Fintype E] (a b : E → V)

def link (e : E) (x : Config V) := spin (x (a e))*spin (x (b e))
def cycles := (univ : Finset (Finset E)).filter (even (link a b))
def colorings := univ.filter (fun x : Config V => ∀ e,x (a e)=x (b e))

theorem lin (e : E) (x y : Config V) :
    link a b e (Tile148.flip x y)=link a b e x*link a b e y := by
  simp only [link,Corner160.mix_spin];ring

theorem link_sq (e : E) (x : Config V) : link a b e x ^ 2=1 := by
  simp only [link,mul_pow,Pauli149.spin_sq,mul_one]

theorem parity_xor (S T : Finset E) (x : Config V) :
    mono (link a b) (S ∆ T) x = mono (link a b) S x * mono (link a b) T x := by
  have h : S ∆ T = (S ∪ T) \ (S ∩ T) := by
    ext e
    rw [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  let f := fun e => link a b e x
  have q : (∏ e ∈ S ∩ T,f e)^2=1 := by rw [←prod_pow]; simp [f,link_sq]
  have z : S ∩ T ⊆ S ∪ T := fun _ h => mem_union.mpr (Or.inl (mem_inter.mp h).1)
  rw [h]
  change (∏ e ∈ (S ∪ T) \ (S ∩ T),f e)=(∏ e ∈ S,f e)*(∏ e ∈ T,f e)
  rw [←prod_union_inter,←prod_sdiff z,mul_assoc,←sq,q,mul_one]

theorem select (x : Config V) :
    (∑ S,mono (link a b) S x) =
      if (∀ e,x (a e)=x (b e)) then (2:ℝ)^Fintype.card E else 0 := by
  have z : (∏ e,(link a b e x+1)) = ∑ S,mono (link a b) S x := by
    rw [prod_add]; simp [mono]
  rw [←z]
  split
  · rename_i g
    simp [link,g,←sq,Pauli149.spin_sq,show (1:ℝ)+1=2 by norm_num]
  · rename_i g
    obtain ⟨e,u⟩ := not_forall.mp g
    apply prod_eq_zero (mem_univ e)
    unfold link
    cases z1 : x (a e) <;> cases z2 : x (b e) <;> norm_num [spin,z1,z2] at u ⊢

theorem count :
    (cycles a b).card * 2^Fintype.card V = (colorings a b).card * 2^Fintype.card E := by
  have h := sum_comm (s:=univ) (t:=univ) (f:=fun S x => mono (link a b) S x)
  simp only [orthogonal (link a b) (lin a b),select,←sum_filter,sum_const,nsmul_eq_mul] at h
  unfold cycles colorings
  exact_mod_cast h

#print axioms count
#print axioms parity_xor
end Axis165
