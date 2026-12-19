import Shell228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset
variable {X D : Type} [DecidableEq X] [Fintype D] (f : X→ℕ)

def hit (A:Finset X) (U:X→D→X) (r:ℕ) (x:X) (d:D) := x∈A ∧ (f x<r ∨ f (U x d)<r)

def aligned (n:ℕ) (A B:Finset X) (U V:X→D→X) :=
  ∀r≤n,∀x d,hit f A U r x d→x∈B ∧ U x d=V x d ∧ f x≤r ∧ f (U x d)≤r

def edgeCost (S:Finset X) (x y:X) : ℕ := if (x∈S ↔ y∈S) then 0 else 1

def edgeMark (A:Finset X) (U:X→D→X) (S:Finset X) (x:X) (d:D) :=
  if x∈A then edgeCost S x (U x d) else 0

def energy (A:Finset X) (U:X→D→X) (S:Finset X) := ∑ x∈A,∑ d,edgeCost S x (U x d)

theorem switchInside (S T:Finset X) (x:X) (r:ℕ)
    (v:r=radius f (S∪T)) (h:f x≤r) : x∈mix f r S T ↔ x∈T := by
  rcases h.eq_or_lt with e|e
  · have u := missing f _ _ (e.trans v)
    simp only [mem_union,not_or] at u
    simp [memMix,u.1,u.2]
  · simp [memMix,e,not_le.mpr e]

theorem stay (A:Finset X) (U:X→D→X) (S T:Finset X) (r:ℕ) (x:X) (d:D)
    (h:¬hit f A U r x d) : edgeMark A U (mix f r S T) x d=edgeMark A U S x d := by
  by_cases k : x∈A
  · have a : ¬f x<r := fun hx=>h ⟨k,.inl hx⟩
    have b : ¬f (U x d)<r := fun hx=>h ⟨k,.inr hx⟩
    simp [edgeMark,edgeCost,memMix,a,b,le_of_not_gt a,le_of_not_gt b]
  · simp [edgeMark,k]

theorem costPair (n:ℕ) (A B:Finset X) (U V:X→D→X) (S T:Finset X) (x:X) (d:D) (r:ℕ)
    (ab:aligned f n A B U V) (ba:aligned f n B A V U) (l:r≤n) (e:r=radius f (S∪T)) :
    edgeMark A U (mix f r S T) x d+edgeMark B V (mix f r T S) x d=
      edgeMark A U S x d+edgeMark B V T x d := by
  by_cases g : hit f A U r x d ∨ hit f B V r x d
  · have h : x∈A ∧ x∈B ∧ U x d=V x d ∧ f x≤r ∧ f (U x d)≤r := by
      rcases g with ga|gb
      · exact ⟨ga.1,ab _ l _ _ ga⟩
      · obtain ⟨p,q,t,y⟩ := ba _ l _ _ gb
        exact ⟨p,gb.1,q.symm,t,by rw [←q];exact y⟩
    obtain ⟨a,b,q,t,y⟩ := h
    have e' : r=radius f (T∪S) := by rw [union_comm T S];exact e
    simp only [edgeMark,if_pos a,if_pos b,←q,edgeCost,switchInside f S T x r e t,
      switchInside f S T _ r e y,switchInside f T S x r e' t,switchInside f T S _ r e' y]
    exact add_comm _ _
  · rw [stay f A U S T r x d (not_or.mp g).1,stay f B V T S r x d (not_or.mp g).2]

theorem energyPad (A B:Finset X) (U:X→D→X) (S:Finset X) (h:A⊆B) :
    energy A U S=∑x∈B,∑d,edgeMark A U S x d := by
  symm
  rw [←sum_subset h (fun x _ hx=>by simp [edgeMark,hx])]
  exact sum_congr rfl (fun x hx=>by simp [edgeMark,hx])

theorem energyPair (n:ℕ) (A B:Finset X) (U V:X→D→X) (S T:Finset X)
    (ab:aligned f n A B U V) (ba:aligned f n B A V U) (h:S.card+T.card≤n) :
    let r:=radius f (S∪T)
    energy A U (mix f r S T)+energy B V (mix f r T S)=energy A U S+energy B V T := by
  let r:=radius f (S∪T)
  have l : r≤n := (radiusBound f S T).trans h
  have u : A⊆A∪B := subset_union_left A B
  have v : B⊆A∪B := subset_union_right A B
  dsimp only
  rw [energyPad A _ _ _ u,energyPad B _ _ _ v,energyPad A _ _ S u,energyPad B _ _ T v,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl (fun d _=>costPair f n A B U V S T x d r ab ba l rfl)

#print axioms switchInside
#print axioms costPair
#print axioms energyPair

end Audit228
end
