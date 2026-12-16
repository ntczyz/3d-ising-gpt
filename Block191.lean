import Bond191

/-! Telescoping a collection of real bond insertions. The two directions
are included exactly once in the comparison with a product of tails. -/
namespace Block191
open Bond191 Kernel189 GraphSources105 Cross189 Double105 Finset
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (a b : I → V) (K : ℝ) (x y : V) (A B : V → ℝ)

def weight (i : I) := A (a i)*B (b i)+A (b i)*B (a i)

def dir (j : I × Bool) := if j.2 then (a j.1,b j.1) else (b j.1,a j.1)

theorem nonneg (E : Finset I) (k : 0≤K) (p q : V) :
    0≤G E a b K p q := div_nonneg (Double105.positive _ _ _ _ _ k) (den_pos _ _ _ _).le

theorem telescope (E R : Finset I) (hk : 0≤K) (ht : 0≤Real.tanh K)
    (sep : ∀ i ∈ R, i∉E)
    (maj : ∀ F ⊆ R, ∀ i ∈ R,
      let g := G (E∪F) a b K
      g x (a i) ≤ A (a i) ∧ g x (b i) ≤ A (b i) ∧
      g y (a i) ≤ B (a i) ∧ g y (b i) ≤ B (b i)) :
    0 ≤ G (E∪R) a b K x y - G E a b K x y ∧
    G (E∪R) a b K x y - G E a b K x y ≤ Real.tanh K*∑ i ∈ R, weight a b A B i := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i R hi ih =>
    have sub : R ⊆ insert i R := subset_insert _ _
    have h := ih (fun j hj => sep j (sub hj))
      (fun F f j hj => maj F (Subset.trans f sub) j (sub hj))
    have u : i∉E∪R := by
      simp [hi,sep i (mem_insert_self _ _)]
    have e := insert_gain (E∪R) a b K hk i u x y
    obtain ⟨r,l,v,w⟩ := maj R sub i (mem_insert_self _ _)
    have z := nonneg a b K (E∪R) hk
    have one := mul_le_mul r w (z y (b i)) ((z x (a i)).trans r)
    have two := mul_le_mul l v (z y (a i)) ((z x (b i)).trans l)
    have t : G (insert i (E∪R)) a b K x y - G (E∪R) a b K x y ≤
        Real.tanh K*weight a b A B i :=
      e.2.trans (mul_le_mul_of_nonneg_left (add_le_add one two) ht)
    rw [union_insert,sum_insert hi]
    constructor <;> linarith only [h.1,h.2,e.1,t]

theorem tails (R : Finset I) (S : Finset V)
    (h : ∀ i ∈ R,a i ∈ S ∧ b i ∈ S)
    (inj : Set.InjOn (dir a b) ↑(R ×ˢ (univ:Finset Bool)))
    (p : ∀ u, 0≤A u) (q : ∀ v, 0≤B v) :
    (∑ i ∈ R, weight a b A B i) ≤ (∑ u ∈ S, A u)*(∑ v ∈ S, B v) := by
  let T := R ×ˢ (univ : Finset Bool)
  let f := fun e : V × V => A e.1*B e.2
  have sub : T.image (dir a b) ⊆ S ×ˢ S := by
    intro t ht
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ht
    have z := h i (mem_product.mp hij).1
    cases j <;> simp [dir,z.1,z.2]
  have e : (∑ i ∈ R, weight a b A B i) = ∑ z ∈ T.image (dir a b), f z := by
    rw [sum_image inj]
    simp [T,sum_product,Fintype.sum_bool,weight,dir,f,add_comm]
  rw [e]
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun ij _ _ => mul_nonneg (p ij.1) (q ij.2)))
  rw [sum_product,sum_mul]
  simp [f,mul_sum]

#print axioms nonneg
#print axioms telescope
#print axioms tails
end
end Block191
