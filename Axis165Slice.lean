import Tile148
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Axis165
abbrev D := Fin 3
variable {V : Type} (s : Finset V) (p : D → V → ℕ) (L : D → ℕ)

def forward (x y : V) (i : D) :=
  (p i y=p i x+1 ∨ (p i x+1=L i ∧ p i y=0)) ∧ ∀ j,j≠i → p j x=p j y

def height (c : D → ℕ) (x : V) :=
  ∑ i,if c i<p i x then p i x else p i x+L i

theorem ascend (c : D → ℕ) {x y : V} {i : D} (e : forward p L x y i)
    (b : c i<L i) (d : p i x≠c i) : height p L c x < height p L c y := by
  unfold height
  rw [←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ (fun j => if c j<p j y then p j y
    else p j y+L j) (mem_univ i)]
  have q : (∑ j∈univ.erase i,if c j<p j x then p j x else p j x+L j) =
      ∑ j∈univ.erase i,if c j<p j y then p j y else p j y+L j :=
    sum_congr rfl (fun j hj => by rw [e.2 j (mem_erase.mp hj).1])
  rw [q]
  have r := e.1
  split_ifs <;> omega

theorem covers (u : s.Nonempty)
    (step : ∀ x ∈ s,∃ y ∈ s,∃ i,forward p L x y i) :
    ∃ i,∀ a < L i,∃ x ∈ s,p i x=a := by
  by_contra z
  push_neg at z
  choose c b h using z
  obtain ⟨x,hx,m⟩ := exists_max_image s (height p L c) u
  obtain ⟨y,hy,i,g⟩ := step x hx
  exact (ascend p L c g (b i) (h i x hx)).not_le (m y hy)

theorem four (q : V → Bool) (u : s.Nonempty)
    (two : ∀ x ∈ s,∃ y ∈ s,∃ z ∈ s,y≠z ∧ q y≠q x ∧ q z≠q x) :
    4 ≤ s.card := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy,z,hz,n,a,b⟩ := two x hx
  obtain ⟨w,hw,v,hv,d,c,e⟩ := two y hy
  have zy : q z=q y := by
    cases h : q z <;> cases j : q x <;> cases k : q y <;> simp_all
  have f : y≠w := fun t => c (congrArg q t.symm)
  have g : y≠v := fun t => e (congrArg q t.symm)
  have i : z≠w := fun t => c ((congrArg q t.symm).trans zy)
  have j : z≠v := fun t => e ((congrArg q t.symm).trans zy)
  have sub : ({y,z,w,v} : Finset V) ⊆ s := by
    intro j r
    simp at r
    rcases r with rfl|rfl|rfl|rfl <;> assumption
  have eq : ({y,z,w,v} : Finset V).card = 4 := by simp [n,f,g,i,j,d]
  exact eq ▸ card_le_card sub

theorem size (u : s.Nonempty)
    (step : ∀ x ∈ s,∃ y ∈ s,∃ i,forward p L x y i)
    (q : V → Bool)
    (two : ∀ i x,x∈s → ∃ y ∈ s,∃ z ∈ s,y≠z ∧ q y≠q x ∧ q z≠q x ∧
      p i y=p i x ∧ p i z=p i x)
    (bounds : ∀ i x,x∈s → p i x < L i) {m : ℕ} (hm : ∀ i,m ≤ L i) :
    4*m ≤ s.card := by
  obtain ⟨i,b⟩ := covers s p L u step
  have z := card_eq_sum_card_fiberwise (f:=p i) (s:=s)
    (t:=range (L i)) (fun x h => mem_range.mpr (bounds i x h))
  rw [z]
  have k : (∑ _ ∈ range (L i),(4:ℕ))=4*L i := by simp [mul_comm]
  refine le_trans (Nat.mul_le_mul_left 4 (hm i)) ?_
  rw [←k]
  apply sum_le_sum
  intro a ha
  obtain ⟨x,hx,w⟩ := b a (mem_range.mp ha)
  apply four _ q ⟨x,mem_filter.mpr ⟨hx,w⟩⟩
  intro y hy
  obtain ⟨j,g⟩ := mem_filter.mp hy
  obtain ⟨v,r,t,t0,d,p1,p2,u1,u2⟩ := two i y j
  exact ⟨v,mem_filter.mpr ⟨r,u1.trans g⟩,t,mem_filter.mpr ⟨t0,u2.trans g⟩,d,p1,p2⟩

#print axioms size
#print axioms covers
#print axioms four
end Axis165
