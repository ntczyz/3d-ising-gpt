import Axis165Slice
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Axis165
variable {V : Type} (s : Finset V) (p : D → V → ℕ) (L : D → ℕ)

theorem third (a b : D) : ∃ c : D,c≠a ∧ c≠b := by
  exact (by decide : ∀ a b : Fin 3,∃ c : Fin 3,c≠a ∧ c≠b) a b

structure Faces (q : V → Bool) where
  dir : V → D → Bool
  normal : V → Bool → D
  move : V → Bool → D → V
  across : ∀ x ∈ s,∀ b i,i ≠ normal x b → move x b i ∈ s
  positive : ∀ x i,forward p L x (move x (dir x i) i) i
  lateral : ∀ x b i j,j ≠ i → p j (move x b i)=p j x
  distinct : ∀ x i j,move x false i ≠ move x true j
  opposite : ∀ x b i,q (move x b i) ≠ q x

theorem faces_lower (u : s.Nonempty) (q : V → Bool) (f : Faces s p L q)
    (bounds : ∀ i x,x∈s → p i x < L i) {m : ℕ} (hm : ∀ i,m ≤ L i) :
    4*m ≤ s.card := by
  apply size s p L u _ q _ bounds hm
  · intro x hx
    obtain ⟨i,g,h⟩ := third (f.normal x false) (f.normal x true)
    have d : i ≠ f.normal x (f.dir x i) := by cases f.dir x i <;> assumption
    exact ⟨_,f.across x hx _ i d,i,f.positive x i⟩
  · intro k x hx
    obtain ⟨i,g,h⟩ := third (f.normal x false) k
    obtain ⟨j,a,b⟩ := third (f.normal x true) k
    exact ⟨_,f.across x hx false i g,_,f.across x hx true j a,f.distinct x i j,
      f.opposite x false i,f.opposite x true j,
      f.lateral x false i k h.symm,f.lateral x true j k b.symm⟩

theorem component_bound [Fintype V] {C : Type} [Fintype C]
    (lab : V → C) (h : Function.Surjective lab) (q : V → Bool)
    (f : ∀ c,Faces (univ.filter (fun x => lab x=c)) p L q)
    (bounds : ∀ i x,p i x < L i) {m : ℕ} (hm : ∀ i,m ≤ L i) :
    Fintype.card C*(4*m) ≤ Fintype.card V := by
  rw [←card_univ,←card_univ,←smul_eq_mul,←sum_const]
  rw [card_eq_sum_card_fiberwise (f:=lab) (s:=univ) (t:=univ) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro c _
  obtain ⟨x,rfl⟩ := h c
  exact faces_lower (univ.filter (fun v => lab v=lab x)) p L ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ q (f _)
    (fun i x _ => bounds i x) hm

#print axioms faces_lower
#print axioms component_bound
end Axis165
