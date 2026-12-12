import Corner160Box
namespace Contrast164
abbrev Site := ℕ × ℕ × ℕ
def coord {a b c : ℕ} (u : Bridge160.Box a b c) : Site :=
  (u.1.val,u.2.1.val,u.2.2.val)

def near (u v : Site) :=
  (u.1=v.1 ∧ u.2.1=v.2.1 ∧ (u.2.2+1=v.2.2 ∨ v.2.2+1=u.2.2)) ∨
  (u.1=v.1 ∧ u.2.2=v.2.2 ∧ (u.2.1+1=v.2.1 ∨ v.2.1+1=u.2.1)) ∨
  (u.2.1=v.2.1 ∧ u.2.2=v.2.2 ∧ (u.1+1=v.1 ∨ v.1+1=u.1))

theorem physical_near {a b c : ℕ} {x y : Bridge160.Box a b c} (h : Bridge160.forward x y) :
    near (coord x) (coord y) := by
  rcases h with ⟨m,n⟩|⟨m,n,p⟩|⟨m,n,p⟩
  · exact Or.inr (Or.inr ⟨congrArg (fun z => z.1.val) n,congrArg (fun z => z.2.val) n,Or.inl m⟩)
  · exact Or.inr (Or.inl ⟨congrArg Fin.val n,congrArg Fin.val p,Or.inl m⟩)
  · exact Or.inl ⟨congrArg Fin.val n,congrArg Fin.val p,Or.inl m⟩

def checker (u : Site) := (u.1+u.2.1+u.2.2)%2

theorem alternate {u v : Site} (h : near u v) : checker u ≠ checker v := by
  unfold near at h
  unfold checker
  omega

def square (i u : Site) :=
  u.1=3*i.1 ∧ 4*i.2.1≤u.2.1 ∧ u.2.1≤4*i.2.1+1 ∧ 4*i.2.2≤u.2.2 ∧ u.2.2≤4*i.2.2+1

abbrev Pack (a b c : ℕ) := Bridge160.Box ((a+2)/3) ((b+2)/4) ((c+2)/4)

theorem size (a b c : ℕ) : Fintype.card (Pack a b c) = ((a+2)/3)*(((b+2)/4)*((c+2)/4)) := by
  simp [Pack,Bridge160.Box]

theorem fits {a b c : ℕ} {i : Pack a b c} {u : Site} (h : square (coord i) u) :
    u.1<a ∧ u.2.1<b ∧ u.2.2<c := by
  unfold square coord at h
  dsimp at h
  omega

def close (u v : Site) :=
  u.1≤v.1+1 ∧ v.1≤u.1+1 ∧ u.2.1≤v.2.1+1 ∧ v.2.1≤u.2.1+1 ∧
  u.2.2≤v.2.2+1 ∧ v.2.2≤u.2.2+1

theorem close_of {u v : Site} (h : near u v) : close u v := by
  unfold close
  unfold near at h
  omega

theorem separated {i j u v w : Site} (p : square i u) (q : square j v) (h : close w u)
    (g : close w v) : i=j := by
  unfold square at p q
  unfold close at h g
  apply Prod.ext _ (Prod.ext _ _) <;> omega

theorem no_touch {i j u v : Site} (p : square i u) (q : square j v) (h : near u v) : i=j :=
  separated p q (by unfold close;omega) (close_of h)

theorem single_neighbor {i j u v w : Site} (p : square i u) (q : square j v)
    (h : near w u) (g : near w v) (out : ¬square i w) : u=v := by
  have e := separated p q (close_of h) (close_of g)
  subst j
  unfold square at p q out
  unfold near at h g
  apply Prod.ext _ (Prod.ext _ _) <;> omega

def left (i : Site) : Site := (3*i.1,4*i.2.1,4*i.2.2)
def right (i : Site) : Site := (3*i.1,4*i.2.1+1,4*i.2.2+1)

theorem no_cross (i j : Site) : ¬ (left i = right j ∨ near (left i) (right j)) := by
  simp only [left,right,near,Prod.mk.injEq]
  omega

#print axioms physical_near
#print axioms alternate
#print axioms fits
#print axioms no_touch
#print axioms single_neighbor
#print axioms no_cross
end Contrast164
