import Corner180Local

namespace Corner180
abbrev Point := ℤ × ℤ × ℤ

def sgn (x : ℤ) : ℤ := if x<0 then -1 else if x=0 then 0 else 1
def mask (p : Point) : Point := (sgn p.1,sgn p.2.1,sgn p.2.2)
def earlier (p : Point) : Prop :=
    p.1<0 ∨ p.1=0 ∧ (p.2.1<0 ∨ p.2.1=0 ∧ p.2.2<0)
def step (x d : ℤ) : Prop := d=0 ∨ (d=1 ∧ 0≤x) ∨ (d= -1 ∧ x≤0)
def legal (p d : Point) : Prop :=
    step p.1 d.1 ∧ step p.2.1 d.2.1 ∧ step p.2.2 d.2.2 ∧ earlier (p+d)
def dist (x : ℤ) : ℤ := if x<0 then -x else x
def mag (p : Point) : Point := (dist p.1,dist p.2.1,dist p.2.2)

theorem before (p : Point) : earlier (mask p) ↔ earlier p := by
  simp only [earlier,mask,sgn]
  split_ifs <;> omega

theorem allowed (x d : ℤ) : step (sgn x) d ↔ step x d := by
  unfold step sgn
  split_ifs <;> omega

theorem update (x d : ℤ) (h : step x d) : sgn (sgn x+d) = sgn (x+d) := by
  unfold step at h
  unfold sgn
  split_ifs <;> omega

theorem same_mask (p d : Point) (h : step p.1 d.1)
    (k : step p.2.1 d.2.1) (l : step p.2.2 d.2.2) :
    mask (mask p+d)=mask (p+d) := by
  exact congrArg₂ Prod.mk (update _ _ h)
    (congrArg₂ Prod.mk (update _ _ k) (update _ _ l))

theorem valid (p d : Point) : legal (mask p) d ↔ legal p d := by
  change (step (sgn p.1) d.1 ∧ step (sgn p.2.1) d.2.1 ∧
    step (sgn p.2.2) d.2.2 ∧ earlier (mask p+d)) ↔ _
  rw [allowed,allowed,allowed]
  constructor
  · rintro ⟨a,b,c,e⟩
    exact ⟨a,b,c,(before _).mp ((same_mask p d a b c) ▸ (before _).mpr e)⟩
  · rintro ⟨a,b,c,e⟩
    refine ⟨a,b,c,(before _).mp ?_⟩
    rw [same_mask p d a b c]
    exact (before _).mpr e

theorem mag_step (x d : ℤ) (h : step x d) : dist (x+d)=dist x+dist d := by
  unfold step at h
  unfold dist
  split_ifs <;> omega

theorem counts (p d : Point) (h : legal p d) : mag (p+d)=mag p+mag d :=
  congrArg₂ Prod.mk (mag_step _ _ h.1)
    (congrArg₂ Prod.mk (mag_step _ _ h.2.1) (mag_step _ _ h.2.2.1))

theorem recover (x y : ℤ) (s : sgn x=sgn y) (m : dist x=dist y) : x=y := by
  unfold sgn at s
  unfold dist at m
  split_ifs at * <;> omega

theorem endpoint (p q : Point) :
    p=q ↔ mask p=mask q ∧ mag p=mag q := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩
    simp only [mask,mag,Prod.mk.injEq] at h k
    exact Prod.ext (recover _ _ h.1 k.1)
      (Prod.ext (recover _ _ h.2.1 k.2.1) (recover _ _ h.2.2 k.2.2))

#print axioms same_mask
#print axioms valid
#print axioms counts
#print axioms endpoint
end Corner180
