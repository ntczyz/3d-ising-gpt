import Mathlib.Data.Real.Basic

namespace RibFill148

-- Representatives of the two half-planes. Left uses x=-i and right x=1+i.
structure Point where
  right : Bool
  i : ℕ
  y : ℤ
deriving DecidableEq

def x (a : Point) : ℤ := if a.right then (a.i:ℤ)+1 else -(a.i:ℤ)
def site (a : Point) := (x a, a.y)
def level (a : Point) : ℕ := a.i + a.y.natAbs
def active (a : Point) : Prop :=
    (a.i%2=0 ∧ 0 ≤ a.y) ∨ (a.i%2=1 ∧ a.y ≤ 0)

def along (a : Point) : Point := ⟨a.right, a.i+1, a.y⟩
def up (a : Point) : Point :=
    ⟨a.right, a.i, if a.i%2=0 then a.y+1 else a.y-1⟩
def spawns (a b : Point) : Prop := active a ∧ (b=along a ∨ b=up a)

def adjacent (a b : Point) : Prop :=
    ((x a-x b).natAbs=1 ∧ a.y=b.y) ∨ (x a=x b ∧ (a.y-b.y).natAbs=1)

theorem coordinates : Function.Bijective site := by
  constructor
  · rintro ⟨r,i,y⟩ ⟨s,j,z⟩
    cases r <;> cases s <;> simp [site,x] <;> omega
  · rintro ⟨i,y⟩
    by_cases h : i ≤ 0
    · exact ⟨⟨false,i.natAbs,y⟩,by simp [site,x,abs_of_nonpos h]⟩
    · exact ⟨⟨true,(i-1).natAbs,y⟩,by simp [site,x,abs_of_nonneg (by omega : 0 ≤ i-1)]⟩

theorem nearest_root (a : Point) :
    min (x a).natAbs (x a-1).natAbs = a.i := by
  rcases a with ⟨r,i,y⟩
  cases r <;> simp [x] <;> omega

theorem neighbours (a b : Point) (h : spawns a b) :
    adjacent a b ∧ level b=level a+1 := by
  rcases a with ⟨r,i,y⟩
  rcases h with ⟨h, rfl|rfl⟩
  · cases r <;> simp [level, adjacent, x, along] <;> omega
  · simp only [active] at h
    simp [level, adjacent, x, up]
    split <;> omega

theorem level_dist (a b : Point) (h : adjacent a b) :
    level b ≤ level a+1 := by
  rcases a with ⟨r,i,y⟩
  rcases b with ⟨s,j,z⟩
  cases r <;> cases s <;> simp [level, adjacent, x] at * <;> omega

theorem different (a : Point) : along a ≠ up a := by
  simp [along,up]

theorem unique_parent (a b c : Point) (ha : spawns a c) (hb : spawns b c) :
    a=b := by
  rcases a with ⟨r,i,y⟩
  rcases b with ⟨s,j,z⟩
  rcases ha with ⟨ha, rfl|rfl⟩ <;> rcases hb with ⟨hb,hb|hb⟩ <;>
    simp [along, up, active] at * <;> (try split_ifs at *) <;> simp_all <;> omega

-- On either half-plane only points of i=0 with y<0 can be missed.
theorem has_parent (b : Point) (eligible : 1 ≤ b.i ∨ active b) (nz : 0 < level b) :
    ∃ a, spawns a b := by
  rcases b with ⟨s,i,y⟩
  simp only [active,level] at eligible nz
  by_cases h : (i%2=0 ∧ 0<y) ∨ (i%2=1 ∧ y<0)
  · refine ⟨⟨s,i,if i%2=0 then y-1 else y+1⟩, ?_, Or.inr ?_⟩
    · simp only [active]
      split <;> omega
    · simp [up]
      split_ifs <;> omega
  · refine ⟨⟨s,i-1,y⟩, ?_, Or.inl ?_⟩
    · simp only [active]
      omega
    · simp [along]
      omega

-- Birth by the actual two-child rule, counted from the measured endpoints.
inductive Born : ℕ → Point → Prop
  | root (r : Bool) : Born 0 ⟨r,0,0⟩
  | grow {n : ℕ} {a b : Point} : Born n a → spawns a b → Born (n+1) b

theorem exact_level {b : Point} {n : ℕ} (h : Born n b) : level b=n := by
  induction h with
  | root => rfl
  | grow _ hs ih => rw [(neighbours _ _ hs).2,ih]

theorem arrived (n : ℕ) (b : Point) (eligible : 1 ≤ b.i ∨ active b)
    (hn : level b=n) : Born n b := by
  induction n generalizing b with
  | zero =>
    rcases b with ⟨s,i,y⟩
    simp only [level] at hn
    have hi : i=0 := by omega
    have hy : y=0 := by omega
    subst i y
    exact Born.root s
  | succ n ih =>
    obtain ⟨a,h⟩ := has_parent b eligible (by omega)
    have hh := (neighbours _ _ h).2
    exact Born.grow (ih a (Or.inr h.1) (by omega)) h

theorem arrival_time (n : ℕ) (b : Point) (hi : 1 ≤ b.i) :
    Born n b ↔ n=b.i+b.y.natAbs := by
  exact ⟨fun h => (exact_level h).symm, fun h => arrived n b (Or.inl hi) h.symm⟩

-- F_r is the set flipped after step r. G_r is its symmetric difference with F_(r-1).
def inF (r : ℕ) (b : Point) : Prop := active b ∧ level b+1=r
def inG (r : ℕ) (b : Point) : Prop := ¬ (inF (r-1) b ↔ inF r b)
def inner (r : ℕ) (b : Point) : Prop := 1 ≤ b.i ∧ level b+3 ≤ r
def chosen (r : ℕ) (a b : Point) : Prop := inF r a ∧ spawns a b
def visited (r : ℕ) (b : Point) : Prop := ∃ n ≤ r, Born n b

theorem flip_time (r : ℕ) (b : Point) :
    inG r b ↔ active b ∧ (r=level b+1 ∨ r=level b+2) := by
  by_cases h : active b
  · simp only [inG,inF,h,true_and]; omega
  · simp [inF,inG,h]

theorem admissible (r : ℕ) (b : Point) (h : inG r b) :
    visited (r-1) b := by
  rw [flip_time] at h
  exact ⟨level b, by omega, arrived _ _ (Or.inr h.1) rfl⟩

theorem released (r : ℕ) (b : Point) (h : inner r b) :
    visited (r-1) b ∧ ¬ inF (r-1) b ∧ ¬ inF r b ∧ ¬ inG r b := by
  rcases h with ⟨hi,hl⟩
  refine ⟨⟨level b, by omega, arrived _ _ (Or.inl hi) rfl⟩, ?_⟩
  rw [flip_time]
  unfold inF
  by_cases h : active b <;> simp [h]
  omega

theorem no_touch (r : ℕ) (a b : Point) (h : chosen r a b) :
    inF r a ∧ ¬ inF r b ∧ ¬ inner r a ∧ ¬ inner r b ∧ ¬ visited (r-1) b := by
  have hh := (neighbours _ _ h.2).2
  have ha := h.1.2
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · unfold inF; omega
  · unfold inner; omega
  · unfold inner; omega
  · rintro ⟨n,hn,hb⟩
    have := exact_level hb
    omega

theorem separator (r : ℕ) (a b : Point) (ha : inner r a) (hab : adjacent a b) :
    ¬ inF r b := by
  have hl := level_dist a b hab
  have hh := ha.2
  unfold inF
  omega

#print axioms coordinates
#print axioms nearest_root
#print axioms neighbours
#print axioms unique_parent
#print axioms arrival_time
#print axioms flip_time
#print axioms admissible
#print axioms released
#print axioms no_touch
#print axioms separator
end RibFill148
