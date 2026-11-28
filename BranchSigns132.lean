import BranchBulk132
import DirectedRod131

namespace BranchSigns132
open Sparse57 (Point)
open Incident102 (tip)
open BranchBulk132 TripodFamily131 AnimalSize131 Place131
noncomputable section

abbrev Sign := Bool × Bool × Bool
def width (a : ℕ) : ℤ := (a:ℤ)+1
def side (e : Bool) (a : ℕ) : ℤ := if e then width a else 0
def flip (e : Bool) (a : ℕ) (u : ℤ) := if e then width a-u else u
def reflect (e : Sign) (l : Lengths) (p : Point) : Point :=
  (flip e.1 l.1 p.1,flip e.2.1 l.2.1 p.2.1,flip e.2.2 l.2.2 p.2.2)
def tri (e : Sign) (l : Lengths) := (shape3 l).image (reflect e l)

theorem invol (e : Sign) (l : Lengths) (p : Point) : reflect e l (reflect e l p)=p := by
  have flip2 (b : Bool) (a : ℕ) (x : ℤ) : flip b a (flip b a x)=x := by cases b <;> simp [flip]
  rcases p with ⟨x,y,z⟩
  simp [reflect,flip2]

theorem along (e : Sign) (l : Lengths) (p : Point) (d : Fin 3) :
    Adj (reflect e l p) (reflect e l (tip (p,d))) := by
  rw [DirectedRod131.adj_spec]
  rcases p with ⟨x,y,z⟩
  fin_cases d
  · cases h : e.1
    · exact Or.inl ⟨0,by simp [tip,reflect,flip,h]⟩
    · exact Or.inr ⟨0,by simp [tip,reflect,flip,h]; omega⟩
  · cases h : e.2.1
    · exact Or.inl ⟨1,by simp [tip,reflect,flip,h]⟩
    · exact Or.inr ⟨1,by simp [tip,reflect,flip,h]; omega⟩
  · cases h : e.2.2
    · exact Or.inl ⟨2,by simp [tip,reflect,flip,h]⟩
    · exact Or.inr ⟨2,by simp [tip,reflect,flip,h]; omega⟩

theorem forward (e : Sign) (l : Lengths) {p q : Point} (h : Adj p q) : Adj (reflect e l p) (reflect e l q) := by
  rcases (DirectedRod131.adj_spec _ _).mp h with ⟨d,rfl⟩|⟨d,rfl⟩
  · exact along e l _ d
  · rw [DirectedRod131.adj_spec,or_comm]
    exact (DirectedRod131.adj_spec _ _).mp (along e l _ d)

theorem same_weight (e : Sign) (l : Lengths) (k : ℕ) :
    Orbit131.weight k (tri e l)=Orbit131.weight k (shape3 l) := by
  apply GraphWeight131.invariant
  · exact (Function.LeftInverse.injective (invol e l)).injOn _
  · intro p _ q _
    exact ⟨fun h => by simpa only [invol] using forward e l h,forward e l⟩

def InRange (a : ℕ) (x : ℤ) := 0≤x ∧ x≤width a
theorem side_range (b : Bool) (a : ℕ) : InRange a (side b a) := by cases b <;> simp [InRange,width,side] <;> omega
theorem side_inj (a : ℕ) {e f : Bool} : side e a=side f a ↔ e=f := by
  cases e <;> cases f <;> simp [side,width] <;> omega
theorem mem_tri (e : Sign) (l : Lengths) (x y z : ℤ) :
    (x,y,z)∈tri e l ↔
      (InRange l.1 x ∧ y=side e.2.1 l.2.1 ∧ z=side e.2.2 l.2.2) ∨
      (x=side e.1 l.1 ∧ InRange l.2.1 y ∧ z=side e.2.2 l.2.2) ∨
      (x=side e.1 l.1 ∧ y=side e.2.1 l.2.1 ∧ InRange l.2.2 z) := by
  have range (b : Bool) (a : ℕ) (v : ℤ) :
      (0≤flip b a v ∧ flip b a v≤(a:ℤ)+1) ↔ InRange a v := by
    cases b
    · rfl
    · simp [InRange,flip,width]
      omega
  have center (b : Bool) (a : ℕ) (v : ℤ) : flip b a v=0 ↔ v=side b a := by cases b <;> simp [flip,side,sub_eq_zero,eq_comm]
  have map_mem : (x,y,z)∈tri e l ↔ reflect e l (x,y,z)∈shape3 l := by
    constructor
    · intro h
      obtain ⟨v,hv,eqn⟩ := Finset.mem_image.mp h
      rwa [←eqn,invol]
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,invol _ _ _⟩
  rw [map_mem]
  simp only [reflect,shape3,TripodFamily131.mem,Nat.cast_add,Nat.cast_one,←and_assoc,range,center]

theorem bounds {e : Sign} {l : Lengths} {x y z : ℤ} (h : (x,y,z)∈tri e l) :
    InRange l.1 x ∧ InRange l.2.1 y ∧ InRange l.2.2 z := by
  rcases (mem_tri _ _ _ _ _).mp h with ⟨a,rfl,rfl⟩|⟨rfl,b,rfl⟩|⟨rfl,rfl,c⟩
  · exact ⟨a,side_range _ _,side_range _ _⟩
  · exact ⟨side_range _ _,b,side_range _ _⟩
  · exact ⟨side_range _ _,side_range _ _,c⟩

theorem xline (e : Sign) (l : Lengths) (x : ℤ) (h : InRange l.1 x) :
    (x,side e.2.1 l.2.1,side e.2.2 l.2.2)∈tri e l := (mem_tri _ _ _ _ _).2 (Or.inl ⟨h,rfl,rfl⟩)
theorem yline (e : Sign) (l : Lengths) (y : ℤ) (h : InRange l.2.1 y) :
    (side e.1 l.1,y,side e.2.2 l.2.2)∈tri e l := (mem_tri _ _ _ _ _).2 (Or.inr (Or.inl ⟨rfl,h,rfl⟩))
theorem zline (e : Sign) (l : Lengths) (z : ℤ) (h : InRange l.2.2 z) :
    (side e.1 l.1,side e.2.1 l.2.1,z)∈tri e l := (mem_tri _ _ _ _ _).2 (Or.inr (Or.inr ⟨rfl,rfl,h⟩))

theorem dims {e f : Sign} {l m : Lengths} (sub : tri e l⊆tri f m) :
    l.1≤m.1 ∧ l.2.1≤m.2.1 ∧ l.2.2≤m.2.2 := by
  have x := (bounds (sub (xline e l _ (side_range true _)))).1.2
  have y := (bounds (sub (yline e l _ (side_range true _)))).2.1.2
  have z := (bounds (sub (zline e l _ (side_range true _)))).2.2.2
  simp [side,width] at x y z
  exact ⟨x,y,z⟩

def vertex (b : Sign) (l : Lengths) : Point := (side b.1 l.1,side b.2.1 l.2.1,side b.2.2 l.2.2)
def close (p t : Sign) := (p.2.1=t.2.1 ∧ p.2.2=t.2.2) ∨ (p.1=t.1 ∧ p.2.2=t.2.2) ∨ (p.1=t.1 ∧ p.2.1=t.2.1)
theorem vertices (p t : Sign) (l : Lengths) : vertex p l∈tri t l ↔ close p t := by
  simp [vertex,mem_tri,side_range,side_inj,close]

theorem distinguish : ∀ t u : Sign,(∀ p : Sign,close p t ↔ close p u) → t=u := by
  unfold close
  decide

def shape (p : Sign × Lengths) := tri p.1 p.2
theorem injective : Function.Injective shape := by
  rintro ⟨e,l⟩ ⟨f,m⟩ eqn
  change tri e l=tri f m at eqn
  obtain ⟨x,y,z⟩ := dims eqn.le
  obtain ⟨x',y',z'⟩ := dims eqn.ge
  have same : l=m := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  subst m
  have ef : e=f := distinguish _ _ (fun p => by rw [←vertices p e l,eqn,vertices])
  rw [ef]

theorem normalized (e : Sign) (l : Lengths) : ∃ h : (tri e l).Nonempty,corner (tri e l) h=0 := by
  have hx := xline e l _ (side_range false _)
  have hy := yline e l _ (side_range false _)
  have hz := zline e l _ (side_range false _)
  let h : (tri e l).Nonempty := ⟨_,hx⟩
  have low (f : Point → ℤ) (p : Point) (hp : p∈tri e l) (zero : f p=0) (ge : ∀ q∈tri e l,0≤f q) :
      lo (tri e l) h f=0 := by
    obtain ⟨v,hv,eqn⟩ := lo_hit _ h f
    exact le_antisymm ((below hp f).trans_eq zero) (eqn ▸ ge v hv)
  have a := low X _ hx rfl (fun ⟨_,_,_⟩ hq => (bounds hq).1.1)
  have b := low Y _ hy rfl (fun ⟨_,_,_⟩ hq => (bounds hq).2.1.1)
  have c := low Z _ hz rfl (fun ⟨_,_,_⟩ hq => (bounds hq).2.2.1)
  refine ⟨h,?_⟩
  rw [corner,a,b,c]
  rfl

end
end BranchSigns132
