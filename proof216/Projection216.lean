import Cut216
set_option autoImplicit false
namespace AllOrders216
open Finset

def yz (p : ℤ×ℤ×ℤ) := (p.2.1,p.2.2)
def xz (p : ℤ×ℤ×ℤ) := (p.1,p.2.2)
def xy (p : ℤ×ℤ×ℤ) := (p.1,p.2.1)

theorem lacksThree (a b c : ℤ×ℤ) (h : ({a,b,c} : Finset (ℤ×ℤ)).card<3) :
    a=b ∨ b=c ∨ c=a := by
  by_contra e
  push_neg at e
  obtain ⟨p,q,r⟩ := e
  rw [card_insert_of_not_mem (by simp [p,Ne.symm r]),card_insert_of_not_mem
    (by simp [q]),card_singleton] at h
  omega

theorem lacksTwo (a b c : ℤ×ℤ) (h : ({a,b,c} : Finset (ℤ×ℤ)).card<2) :
    a=b ∧ b=c := by
  have e := card_le_one.mp (show ({a,b,c} : Finset (ℤ×ℤ)).card≤1 by omega)
  exact ⟨e a (by simp) b (by simp),e b (by simp) c (by simp)⟩

theorem three_projection (x y z : ℤ × ℤ × ℤ) (h : x≠y) (p : y≠z) (q : z≠x) :
    (({yz x,yz y,yz z} : Finset (ℤ × ℤ)).card +
     ({xz x,xz y,xz z} : Finset (ℤ × ℤ)).card +
     ({xy x,xy y,xy z} : Finset (ℤ × ℤ)).card) ≥ 7 := by
  have j (a b c : ℤ×ℤ) : 1≤({a,b,c} : Finset (ℤ×ℤ)).card :=
    card_pos.mpr ⟨a,by simp⟩
  suffices 14≤2*(({yz x,yz y,yz z} : Finset (ℤ × ℤ)).card +
      ({xz x,xz y,xz z} : Finset (ℤ × ℤ)).card +
      ({xy x,xy y,xy z} : Finset (ℤ × ℤ)).card) by omega
  apply threeFloor _ _ _ (j _ _ _) (j _ _ _) (j _ _ _)
  all_goals
    obtain ⟨a,b,c⟩ := x
    obtain ⟨d,e,f⟩ := y
    obtain ⟨g,i,k⟩ := z
    try (intro r;constructor)
  all_goals
    by_contra s
    push_neg at s
    try have w := lacksTwo _ _ _ (lt_of_eq_of_lt r (by decide : 1<2))
    have m := @lacksThree
    simp only [yz,xz,xy,ne_eq,Prod.mk.injEq] at *
  all_goals try
    have v := m _ _ _ s
    simp only [Prod.mk.injEq] at v
    omega
  · obtain ⟨l,n,o⟩ := s
    have v := m _ _ _ l
    have w := m _ _ _ n
    have u := m _ _ _ o
    simp only [Prod.mk.injEq] at v w u
    omega

theorem anyThree (A : Finset (ℤ×ℤ×ℤ)) (x y z : ℤ×ℤ×ℤ) (h : x≠y)
    (p : y≠z) (q : z≠x) (i : x∈A) (j : y∈A) (k : z∈A) :
    14≤2*((A.image yz).card+(A.image xz).card+(A.image xy).card) := by
  have l (f : ℤ×ℤ×ℤ → ℤ×ℤ) :
      ({f x,f y,f z} : Finset (ℤ×ℤ)).card ≤ (A.image f).card := by
    apply card_le_card
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact mem_image_of_mem f i
    · exact mem_image_of_mem f j
    · exact mem_image_of_mem f k
  have m := three_projection _ _ _ h p q
  have a := l yz
  have b := l xz
  have c := l xy
  omega

#print axioms lacksThree
#print axioms lacksTwo
#print axioms three_projection
#print axioms anyThree
end AllOrders216
