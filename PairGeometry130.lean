import RectMono130

namespace PairGeometry130
open scoped BigOperators
open RectGas130 RectMono130
noncomputable section

def p (l : Nat) : C := (l+1,l+1,l+1)
def q (l : Nat) : C := (l+2,l+1,l+1)
def E (l : Nat) := sites (dimX (l+1)) (dim (l+1)) (dim (l+1))
def L (l : Nat) := left (dimX (l+1)) (dim (l+1)) (dim (l+1))
def R (l : Nat) := right (dimX (l+1)) (dim (l+1)) (dim (l+1))
def first (l : Nat) := L l (mark (l+1))
def second (l : Nat) := R l (mark (l+1))

def jointAt {V : Type} (a b x y : V) := (a=x ∧ b=y) ∨ (a=y ∧ b=x)
def outerAt {V : Type} (a b x y : V) := (a=x ∧ b≠x ∧ b≠y) ∨ (b=x ∧ a≠x ∧ a≠y)

def leftFive (l : Nat) : Finset Bond :=
  {.x l (l+1) (l+1),.y (l+1) l (l+1),.y (l+1) (l+1) (l+1),
   .z (l+1) (l+1) l,.z (l+1) (l+1) (l+1)}
def rightFive (l : Nat) : Finset Bond :=
  {.x (l+2) (l+1) (l+1),.y (l+2) l (l+1),.y (l+2) (l+1) (l+1),
   .z (l+2) (l+1) l,.z (l+2) (l+1) (l+1)}

theorem left_card (l : Nat) : (leftFive l).card=5 := by simp [leftFive]
theorem right_card (l : Nat) : (rightFive l).card=5 := by simp [rightFive]
theorem joint_coord (l : Nat) (e : Bond) :
    jointAt (lower e) (upper e) (p l) (q l) ↔ e=mark (l+1) := by
  cases e <;> simp [jointAt,lower,upper,p,q,mark] <;> first | omega | constructor <;> intros <;> omega
theorem left_coord (l : Nat) (e : Bond) :
    outerAt (lower e) (upper e) (p l) (q l) ↔ e∈leftFive l := by
  cases e <;> simp [outerAt,lower,upper,p,q,leftFive] <;> omega
theorem right_coord (l : Nat) (e : Bond) :
    outerAt (lower e) (upper e) (q l) (p l) ↔ e∈rightFive l := by
  cases e <;> simp [outerAt,lower,upper,p,q,rightFive] <;> omega
theorem left_sub (l : Nat) : leftFive l⊆E l := by
  intro e h
  simp only [leftFive,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [E,sites_x,sites_y,sites_z,dim,dimX] <;> omega
theorem right_sub (l : Nat) : rightFive l⊆E l := by
  intro e h
  simp only [rightFive,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [E,sites_x,sites_y,sites_z,dim,dimX] <;> omega

theorem point_eq_iff {X Y Z : Nat} {a b : C} (ha : InBox X Y Z a) (hb : InBox X Y Z b) :
    point X Y Z a=point X Y Z b ↔ a=b := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨x,y,z⟩ := b
  obtain ⟨hi,hj,hk⟩ := ha
  obtain ⟨hx,hy,hz⟩ := hb
  simp [point,hi,hj,hk,hx,hy,hz,vertices,Prod.mk.injEq,Fin.mk.injEq]

theorem points_ne (l : Nat) : first l≠second l := by
  have h := valid (mark_valid (l+1))
  change ¬point _ _ _ _=point _ _ _ _
  rw [point_eq_iff h.1 h.2]
  simp [mark,lower,upper]

theorem joint_geom {l : Nat} {e : Bond} (he : e∈E l) :
    jointAt (L l e) (R l e) (first l) (second l) ↔ e=mark (l+1) := by
  have h := valid (mark_valid (l+1))
  have g := valid he
  unfold jointAt L R first second left right
  simp only [L,R,left,right,point_eq_iff g.1 h.1,point_eq_iff g.2 h.2,point_eq_iff g.1 h.2,point_eq_iff g.2 h.1]
  exact joint_coord l e
theorem left_geom {l : Nat} {e : Bond} (he : e∈E l) :
    outerAt (L l e) (R l e) (first l) (second l) ↔ e∈leftFive l := by
  have h := valid (mark_valid (l+1))
  have g := valid he
  unfold outerAt L R first second left right
  simp only [L,R,left,right,ne_eq,point_eq_iff g.1 h.1,point_eq_iff g.2 h.2,point_eq_iff g.1 h.2,point_eq_iff g.2 h.1]
  exact left_coord l e
theorem right_geom {l : Nat} {e : Bond} (he : e∈E l) :
    outerAt (L l e) (R l e) (second l) (first l) ↔ e∈rightFive l := by
  have h := valid (mark_valid (l+1))
  have g := valid he
  unfold outerAt L R first second left right
  simp only [L,R,left,right,ne_eq,point_eq_iff g.1 h.1,point_eq_iff g.2 h.2,point_eq_iff g.1 h.2,point_eq_iff g.2 h.1]
  exact right_coord l e

theorem spin_weight (X Y Z : Nat) (w : ℝ) (s : vertices X Y Z → Bool) :
    spinWt X Y Z (fun _ => w) s =
      w^(∑ i∈sites X Y Z,if s (left X Y Z i)=s (right X Y Z i) then 0 else 1 : Nat) := by
  simp only [spinWt,Finset.prod_const]
  congr 1
  unfold occupied
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [read_eq]
  simp only [spinAt,at_point s _ (valid hi).1,at_point s _ (valid hi).2,left,right]
  have bits (b c : Bool) : (if xor b c=true then 1 else 0 : Nat)=(if b=c then 0 else 1) := by
    cases b <;> cases c <;> rfl
  exact bits _ _

theorem spin_observable (X Y Z : Nat) (a : Bond) (ha : a∈sites X Y Z) (w : ℝ)
    (s : vertices X Y Z → Bool) :
    observable X Y Z (fun _ => w) a s =
      (if s (left X Y Z a)=s (right X Y Z a) then 1 else -1)*spinWt X Y Z (fun _ => w) s := by
  simp only [observable,ends_eq,spinAt,at_point s _ (valid ha).1,at_point s _ (valid ha).2,left,right]
  have bits (b c : Bool) : spinSign b*spinSign c=(if b=c then 1 else -1 : ℝ) := by
    cases b <;> cases c <;> simp [spinSign]
  rw [bits]

theorem joint_set (l : Nat) : 
    ((E l).filter (fun i => (L l i=first l ∧ R l i=second l) ∨ (L l i=second l ∧ R l i=first l)))=
    {mark (l+1)} := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_singleton]
  change (e∈E l ∧ jointAt _ _ _ _) ↔ _
  constructor
  · rintro ⟨he,h⟩
    exact (joint_geom he).1 h
  · rintro rfl
    exact ⟨mark_valid _,(joint_geom (mark_valid (l+1))).2 rfl⟩

theorem left_set (l : Nat) :
    ((E l).filter (fun i => (L l i=first l ∧ R l i≠first l ∧ R l i≠second l) ∨
      (R l i=first l ∧ L l i≠first l ∧ L l i≠second l)))=leftFive l := by
  ext e
  simp only [Finset.mem_filter]
  change (e∈E l ∧ outerAt _ _ _ _) ↔ _
  constructor
  · rintro ⟨he,h⟩
    exact (left_geom he).1 h
  · exact fun h => ⟨left_sub _ h,(left_geom (left_sub _ h)).2 h⟩

theorem right_set (l : Nat) :
    ((E l).filter (fun i => (L l i=second l ∧ R l i≠second l ∧ R l i≠first l) ∨
      (R l i=second l ∧ L l i≠second l ∧ L l i≠first l)))=rightFive l := by
  ext e
  simp only [Finset.mem_filter]
  change (e∈E l ∧ outerAt _ _ _ _) ↔ _
  constructor
  · rintro ⟨he,h⟩
    exact (right_geom he).1 h
  · exact fun h => ⟨right_sub _ h,(right_geom (right_sub _ h)).2 h⟩

end
end PairGeometry130
