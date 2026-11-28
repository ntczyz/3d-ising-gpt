import WallLocal131
import RectMono130
import CubicBranch130

namespace WallBox131
open RectGas130 RectMono130 WallGas130 WallLocal131 JetDisk130
open scoped BigOperators
noncomputable section

inductive Plane | xy | xz | yz
def face : Plane → C → Finset Bond
  | .xy => RectGas130.xy
  | .xz => RectGas130.xz
  | .yz => RectGas130.yz
def add (o p : C) : C := (o.1+p.1,o.2.1+p.2.1,o.2.2+p.2.2)
def move (o : C) : Bond → Bond
  | .x i j k => .x (o.1+i) (o.2.1+j) (o.2.2+k)
  | .y i j k => .y (o.1+i) (o.2.1+j) (o.2.2+k)
  | .z i j k => .z (o.1+i) (o.2.1+j) (o.2.2+k)
def emb (o : C) : Bond ↪ Bond := ⟨move o,by intro a b eqn; cases a <;> cases b <;> simp_all [move]⟩
theorem lower_map (o : C) (e : Bond) : lower (emb o e)=add o (lower e) := by cases e <;> rfl
theorem face_map (o p : C) (i : Plane) : (face i p).map (emb o)=face i (add o p) := by
  rcases p with ⟨a,b,c⟩
  cases i <;> simp [face,xy,xz,yz,add,emb,move,Nat.add_assoc]

def near (p q : C) := p.1≤q.1 ∧ q.1≤p.1+1 ∧ p.2.1≤q.2.1 ∧ q.2.1≤p.2.1+1 ∧
  p.2.2≤q.2.2 ∧ q.2.2≤p.2.2+1
theorem nearby (i : Plane) (p : C) {e : Bond} (he : e∈face i p) : near p (lower e) := by
  rcases p with ⟨a,b,c⟩
  cases i <;> simp only [face,xy,xz,yz,Finset.mem_insert,Finset.mem_singleton] at he <;>
    rcases he with (rfl|rfl|rfl|rfl) <;> simp [near,lower]
theorem ordinary {X Y Z : Nat} {f : Finset Bond} (hf : f∈(grid X Y Z).faces) :
    ∃ i p,f=face i p := by
  change f∈(_∪_)∪_ at hf
  simp only [Finset.mem_union,Finset.mem_image] at hf
  rcases hf with (⟨p,_,rfl⟩|⟨p,_,rfl⟩)|⟨p,_,rfl⟩
  · exact ⟨.xy,p,rfl⟩
  · exact ⟨.xz,p,rfl⟩
  · exact ⟨.yz,p,rfl⟩

def gap (n m : Nat) := max (n-m) (m-n)
def height (o : C) (e : Bond) :=
  let q := lower e
  max (gap q.1 o.1) (max (gap q.2.1 o.2.1) (gap q.2.2 o.2.2))
theorem band (o : C) (e : Bond) (k : Nat) :
    height o e≤k ↔ (lower e).1≤o.1+k ∧ o.1≤(lower e).1+k ∧
      (lower e).2.1≤o.2.1+k ∧ o.2.1≤(lower e).2.1+k ∧
      (lower e).2.2≤o.2.2+k ∧ o.2.2≤(lower e).2.2+k := by
  simp only [height,gap,max_le_iff]; omega
theorem lip (X Y Z : Nat) (o : C) : Lipschitz (grid X Y Z) (height o) := by
  intro f hf x hx y hy
  obtain ⟨i,p,rfl⟩ := ordinary hf
  have dx := nearby i p hx
  have dy := nearby i p hy
  have h := (band o y (height o y)).mp le_rfl
  rw [band]
  unfold near at dx dy
  omega

def strict (X Y Z : Nat) (p : C) := p.1<X ∧ p.2.1<Y ∧ p.2.2<Z
def positive (p : C) := 0<p.1 ∧ 0<p.2.1 ∧ 0<p.2.2
theorem exists_face {X Y Z : Nat} {p : C} (hp : strict X Y Z p) (i : Plane) :
    face i p∈(grid X Y Z).faces := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨hx,hy,hz⟩ := hp
  change x<X at hx
  change y<Y at hy
  change z<Z at hz
  change _ ∈ (_∪_)∪_
  cases i
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y,z),by simp [coords,hx,hy]; omega,rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y,z),by simp [coords,hx,hz]; omega,rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y,z),by simp [coords,hy,hz]; omega,rfl⟩)

def AllFaces (d : Finset Bond) := ∀ i p,Even ((face i p)∩d).card
theorem closed_iff {X Y Z : Nat} {d : Finset Bond}
    (inner : ∀ x∈d,strict X Y Z (lower x)) :
    (grid X Y Z).Closed d ↔ AllFaces d := by
  constructor
  · intro h i p
    by_cases non : ((face i p)∩d).Nonempty
    · obtain ⟨x,hx⟩ := non
      obtain ⟨hit,mem⟩ := Finset.mem_inter.mp hx
      have ne := nearby i p hit
      have si := inner x mem
      exact h _ (exists_face (by unfold strict near at *; omega) i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]; simp
  · intro h f hf; obtain ⟨i,p,rfl⟩ := ordinary hf; exact h i p

theorem translate_closed (o : C) (d : Finset Bond) (inside : ∀ e∈d,positive (lower e)) :
    AllFaces (d.map (emb o)) ↔ AllFaces d := by
  have mapped (i : Plane) (p : C) :
      ((face i (add o p))∩d.map (emb o)).card=((face i p)∩d).card := by
    rw [←face_map,←Finset.map_inter,Finset.card_map]
  constructor
  · intro h i p; rw [←mapped i p]; exact h _ _
  · intro h i q
    by_cases non : ((face i q)∩d.map (emb o)).Nonempty
    · obtain ⟨x,hx⟩ := non
      obtain ⟨hit,mem⟩ := Finset.mem_inter.mp hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp mem
      have near := nearby i q hit
      rw [lower_map] at near
      have pos := inside e he
      dsimp [WallBox131.near,add] at near
      unfold positive at pos
      let p : C := (q.1-o.1,q.2.1-o.2.1,q.2.2-o.2.2)
      have eq : q=add o p := by
        apply Prod.ext <;> dsimp [p,add]
        · omega
        · apply Prod.ext <;> dsimp <;> omega
      rw [eq,mapped]; exact h _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]; simp
end
end WallBox131
