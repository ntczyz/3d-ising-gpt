import Principal220
set_option autoImplicit false
namespace Lattice220
open Filter Finset
open scoped Topology
variable {I : Type} [Fintype I]

def realised (t : ℝ) (d : I→ℕ) (P : (I→ℝ)→Prop) :=
  ∀B:ℕ,0<B→∀u:I→ℕ,(∀i,2*u i<B)→
    ∃x:ℕ→I→ℝ,∃c:I→ℝ,(∀i,c i≠0) ∧ (∀ᶠn in atTop,P (x n)) ∧
      ∀i,Tendsto (fun n=>x n i/(t^n)^(B*d i+2*u i)) atTop (𝓝 (c i))

theorem mapCost (d a u : I→ℕ) (B : ℕ) (p : ∀i,2*u i<B) :
    cost (fun i=>B*d i+2*u i) a ≤ B*cost (fun i=>d i+1) a := by
  rw [cost,cost,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_assoc,mul_add B (d i) 1,mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (le_of_lt (p i)) _)

theorem separating_family (t : ℝ) (d : I→ℕ) (P : (I→ℝ)→Prop) (h : realised t d P)
    (p : 0<t) (q : t<1) (S : Finset (I→ℕ)) (a : (I→ℕ)→ℝ)
    (v : I→ℕ) (hv : v ∈ S) (z : ∀u∈S,a u≠0) :
    ∃B:ℕ,0<B ∧ ∃x:ℕ→I→ℝ,∃D:ℕ,∃L:ℝ,L≠0 ∧ D≤B*cost (fun i=>d i+1) v ∧
    (∀ᶠn in atTop,P (x n)) ∧ (∀i,∃e:ℕ,∃c:ℝ,B*d i≤e ∧
         Tendsto (fun n=>x n i/(t^n)^e) atTop (𝓝 c)) ∧
    Tendsto (fun n=>evalP S a (x n)/(t^n)^D) atTop (𝓝 L) := by
  obtain ⟨B,b,u,w,j⟩ := labelled S d
  obtain ⟨x,c,cne,r,hx⟩ := h B b u w
  obtain ⟨m,hm,l,s⟩ := principal t p q _ S a c x hx j ⟨v,hv⟩
  refine ⟨B,b,x,_,_,mul_ne_zero (z m hm) ?_,
     le_trans (l v hv) (mapCost d v u B w),r,?_,s⟩
  · exact prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (cne i))
  · intro i
    exact ⟨_,_,Nat.le_add_right _ _,hx i⟩

theorem no_common_polynomial (t : ℝ) (d : I→ℕ) (P : (I→ℝ)→Prop) (h : realised t d P)
    (p : 0<t) (q : t<1) (S : Finset (I→ℕ)) (a : (I→ℕ)→ℝ)
    (ne : S.Nonempty) (z : ∀u∈S,a u≠0) : ¬∀x,P x→evalP S a x=0 := by
  obtain ⟨v,hv⟩ := ne
  obtain ⟨_,_,x,D,L,l,_,r,_,s⟩ := separating_family t d P h p q S a v hv z
  intro e
  have u : (fun n=>evalP S a (x n)/(t^n)^D) =ᶠ[atTop] fun _=>0 := by
    filter_upwards [r] with n b
    rw [e (x n) b,zero_div]
  exact l (tendsto_nhds_unique (s.congr' u) tendsto_const_nhds)

#print axioms mapCost
#print axioms separating_family
#print axioms no_common_polynomial
end Lattice220
