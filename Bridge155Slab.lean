import Bridge155Flip
open scoped Matrix BigOperators
open Finset Tile148 Contact154 Pauli149
noncomputable section
namespace Bridge155
variable {I : Type*} [Fintype I] [DecidableEq I] {H : ℕ}
local notation "U" => Config I

def along (I : Type*) (H : ℕ) :
    Fin (H+1) × (I×I) ↪ Site I H × Site I H where
  toFun a := ((a.2.1,a.1),(a.2.2,a.1))
  inj' := by
    intro a b e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1.2 (Prod.ext e.1.1 e.2.1)

def across (I : Type*) (H : ℕ) :
    Fin H × I ↪ Site I H × Site I H where
  toFun a := ((a.2,a.1.castSucc),(a.2,a.1.succ))
  inj' := by
    intro a b e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Fin.ext (congrArg (fun k : Fin (H+1) => k.val) e.1.2)) e.1.1

theorem slab_split (H : ℕ) (F : Finset (I×I)) :
    slab H F = (univ ×ˢ F).map (along I H) ∪ univ.map (across I H) := by
  ext z
  obtain ⟨⟨i,a⟩,j,b⟩ := z
  simp only [slab,mem_filter,mem_univ,true_and,mem_union,mem_map,mem_product]
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact Or.inl ⟨(a,i,j),h,rfl⟩
    · let k : Fin H := ⟨a.val,by omega⟩
      have e : k.castSucc=a := rfl
      have f : k.succ=b := Fin.ext h
      exact Or.inr ⟨(k,i),by simp [across,e,f]⟩
  · rintro (⟨x,h,e⟩|⟨x,e⟩)
    · simp only [along,Function.Embedding.coeFn_mk,Prod.mk.injEq] at e
      exact Or.inl ⟨e.1.2.symm.trans e.2.2,by rw [←e.1.1,←e.2.1]; exact h⟩
    · simp only [across,Function.Embedding.coeFn_mk,Prod.mk.injEq] at e
      exact Or.inr ⟨e.1.1.symm.trans e.2.1,by rw [←e.1.2,←e.2.2]; rfl⟩

theorem slab_disjoint (H : ℕ) (F : Finset (I×I)) :
    Disjoint ((univ ×ˢ F).map (along I H)) (univ.map (across I H)) := by
  rw [disjoint_left]
  intro e a b
  obtain ⟨x,_,rfl⟩ := mem_map.mp a
  obtain ⟨y,_,p⟩ := mem_map.mp b
  have g : y.1.castSucc = y.1.succ :=
    (congrArg (fun e : Site I H × Site I H => e.1.2) p).trans
      (congrArg (fun e : Site I H × Site I H => e.2.2) p).symm
  have h : y.1.val=y.1.val+1 := congrArg Fin.val g
  omega

def stack (x : Line U (H+1)) : Config (Site I H) := fun i => x i.2 i.1

def stackEquiv (I : Type*) (H : ℕ) : Line (Config I) (H+1) ≃ Config (Site I H) where
  toFun := stack
  invFun x k i := x (i,k)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem vertical (t : ℝ) (x y : Line U (H+1)) :
    V t (stack x) (stack y) = ∏ j, V t (x j) (y j) := by
  rw [V,Matrix.of_apply,Fintype.prod_prod_type,prod_comm]
  rfl

theorem pair_factor (t : ℝ) (x y : U) :
    (∏ i, (1+t*spin (x i)*spin (y i))) = 2^Fintype.card I * V t x y := by
  rw [V,Matrix.of_apply]
  have eq (i : I) : 1+t*spin (x i)*spin (y i) = 2*edge t (x i) (y i) := by
    rw [edge]
    ring
  simp only [eq,prod_mul_distrib,prod_const,card_univ]

theorem slab_plane (t : ℝ) (F : Finset (I×I)) (x : Line U (H+1)) :
    plane t (slab H F) (stack x) = (∏ j, plane t F (x j)) *
      ∏ j : Fin H, (2^Fintype.card I * V t (x j.castSucc) (x j.succ)) := by
  rw [plane,slab_split,prod_union (slab_disjoint H F),prod_map,prod_map,
    prod_product,Fintype.prod_prod_type]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [pair,across,Function.Embedding.coeFn_mk,stack,←mul_assoc]
  exact pair_factor t _ _

#print axioms slab_split
#print axioms slab_disjoint
#print axioms vertical
#print axioms slab_plane
end Bridge155
