import RectDisk130

namespace EvenWall130
open RectGas130
open scoped BigOperators
noncomputable section

def flip (a b : Bool) : ℕ := if xor a b then 1 else 0

theorem line_mod (s : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, flip (s i) (s (i+1))) % 2 = flip (s 0) (s n) := by
  induction n with
  | zero => cases h : s 0 <;> simp [flip,h]
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.add_mod,ih]
    cases s 0 <;> cases s n <;> cases s (n+1) <;> decide

theorem line_even (s : ℕ → Bool) (n : ℕ) (ends : s 0 = s n) :
    Even (∑ i ∈ Finset.range n,flip (s i) (s (i+1))) := by
  rw [Nat.even_iff,line_mod,ends]
  cases s n <;> rfl

theorem sum_even {I : Type*} (S : Finset I) (f : I → ℕ)
    (h : ∀ i∈S,Even (f i)) : Even (∑ i∈S,f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

def bx : C → Bond := fun p => .x p.1 p.2.1 p.2.2
def byy : C → Bond := fun p => .y p.1 p.2.1 p.2.2
def bz : C → Bond := fun p => .z p.1 p.2.1 p.2.2

theorem sum_sites (X Y Z : ℕ) (g : Bond → ℕ) :
    ∑ e∈sites X Y Z,g e =
    (∑ i∈Finset.range X,∑ j∈Finset.range (Y+1),∑ k∈Finset.range (Z+1),g (.x i j k)) +
    (∑ i∈Finset.range (X+1),∑ j∈Finset.range Y,∑ k∈Finset.range (Z+1),g (.y i j k)) +
    (∑ i∈Finset.range (X+1),∑ j∈Finset.range (Y+1),∑ k∈Finset.range Z,g (.z i j k)) := by
  let A := (coords X (Y+1) (Z+1)).image bx
  let B := (coords (X+1) Y (Z+1)).image byy
  let D := (coords (X+1) (Y+1) Z).image bz
  have ab : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro _ he hf
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q,_,eq⟩ := Finset.mem_image.mp hf
    cases eq
  have ad : Disjoint (A∪B) D := by
    rw [Finset.disjoint_left]
    rintro _ he hf
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    rcases Finset.mem_union.mp he with h|h <;> obtain ⟨q,_,eq⟩ := Finset.mem_image.mp h <;> cases eq
  have ix : Function.Injective bx := by rintro ⟨i,j,k⟩ ⟨p,q,r⟩ h; simpa [bx] using h
  have iy : Function.Injective byy := by rintro ⟨i,j,k⟩ ⟨p,q,r⟩ h; simpa [byy] using h
  have iz : Function.Injective bz := by rintro ⟨i,j,k⟩ ⟨p,q,r⟩ h; simpa [bz] using h
  change (∑ e∈(A∪B)∪D,g e) = _
  rw [Finset.sum_union ad,Finset.sum_union ab]
  simp only [A,B,D,Finset.sum_image (fun _ _ _ _ e => ix e),
    Finset.sum_image (fun _ _ _ _ e => iy e),
    Finset.sum_image (fun _ _ _ _ e => iz e),coords,Finset.sum_product,bx,byy,bz]


theorem occupied_even {X Y Z : ℕ} {root : Bool} (s : vertices X Y Z → Bool) (hs : AllShell root s) :
    Even (occupied X Y Z (extend s)).card := by
  let f := extend s
  unfold occupied
  rw [Finset.card_filter,sum_sites]
  change Even (((∑ i∈Finset.range X,∑ j∈Finset.range (Y+1),∑ k∈Finset.range (Z+1),
    flip (f i j k) (f (i+1) j k))) + (∑ i∈Finset.range (X+1),∑ j∈Finset.range Y,∑ k∈Finset.range (Z+1),
    flip (f i j k) (f i (j+1) k)) + (∑ i∈Finset.range (X+1),∑ j∈Finset.range (Y+1),∑ k∈Finset.range Z,
    flip (f i j k) (f i j (k+1))))
  refine Even.add (Even.add ?_ ?_) ?_
  · rw [Finset.sum_comm]
    apply sum_even
    intro j hj
    rw [Finset.sum_comm]
    apply sum_even
    intro k hk
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    apply line_even (fun i => f i j k)
    exact (hs _ _ _ (by omega) (by omega) (by omega) (by tauto)).trans
      (hs _ _ _ (by omega) (by omega) (by omega) (by tauto)).symm
  · apply sum_even
    intro i hi
    rw [Finset.sum_comm]
    apply sum_even
    intro k hk
    have hi' := Finset.mem_range.mp hi
    have hk' := Finset.mem_range.mp hk
    apply line_even (fun j => f i j k)
    exact (hs _ _ _ (by omega) (by omega) (by omega) (by tauto)).trans
      (hs _ _ _ (by omega) (by omega) (by omega) (by tauto)).symm
  · apply sum_even
    intro i hi
    apply sum_even
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    apply line_even (fun k => f i j k)
    exact (hs _ _ _ (by omega) (by omega) (by omega) (by tauto)).trans
      (hs _ _ _ (by omega) (by omega) (by omega) (by tauto)).symm

theorem spinWt_neg {F : Type} [CommRing F] {X Y Z : ℕ} {root : Bool}
    (s : vertices X Y Z → Bool) (hs : AllShell root s) (w : F) :
    spinWt X Y Z (fun _ => -w) s = spinWt X Y Z (fun _ => w) s := by
  simp only [spinWt,Finset.prod_const]
  exact (occupied_even s hs).neg_pow w

theorem partition_neg {F : Type} [CommRing F] (X Y Z : ℕ) (root : Bool) (w : F) :
    (grid X Y Z).Z (fun _ => -w) (inside X Y Z) = (grid X Y Z).Z (fun _ => w) (inside X Y Z) := by
  rw [←physical_shell X Y Z root,←physical_shell X Y Z root]
  exact Finset.sum_congr rfl (fun s _ => spinWt_neg s.val s.property w)

theorem marked_neg {F : Type} [CommRing F] (X Y Z : ℕ) (root : Bool) (a : Bond) (w : F) :
    (∑ s : {s : vertices X Y Z → Bool // AllShell root s}, observable X Y Z (fun _ => -w) a s.val) =
    ∑ s : {s : vertices X Y Z → Bool // AllShell root s}, observable X Y Z (fun _ => w) a s.val := by
  apply Finset.sum_congr rfl
  intro s _
  simp only [observable,spinWt_neg s.val s.property w]

end
end EvenWall130
