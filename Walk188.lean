import Boundary188
import Box188

/-! The order-two spin inputs as lists of paths. The infinite mask is
the predicate constantly true; there is no assumption about an outer box.
A repeated endpoint contributes its multiplicity once for each occurrence. -/
namespace Walk188
open Closure188

theorem orient {α : Type} (e f : α → Prop) (a b : α)
    (noE : ¬ (e a ∧ e b)) (noF : ¬ (f a ∧ f b))
    (ends : ∀ z, (¬ (e z ↔ f z)) ↔ z=a ∨ z=b) :
    (e a ∧ ¬ f a ∧ f b ∧ ¬ e b) ∨ (f a ∧ ¬ e a ∧ e b ∧ ¬ f b) := by
  have ha := (ends a).2 (Or.inl rfl)
  have hb := (ends b).2 (Or.inr rfl)
  by_cases h : e a
  · have v : ¬ e b := fun r => noE ⟨h,r⟩
    exact Or.inl ⟨h,fun f' => ha (iff_of_true h f'), by
      by_contra r
      exact hb (iff_of_false v r), v⟩
  · have u : f a := by
      by_contra r
      exact ha (iff_of_false h r)
    have v : ¬ f b := fun r => noF ⟨u,r⟩
    exact Or.inr ⟨u,h, by
      by_contra r
      exact hb (iff_of_false r v), v⟩

theorem common {α : Type} (a b u v : α)
    (ab : a ≠ b) (ua : u ≠ a) (ub : u ≠ b) :
    (∀ z, (¬ ((z=a ∨ z=u) ↔ (z=b ∨ z=v))) ↔ z=a ∨ z=b) ↔ u=v := by
  constructor
  · intro h
    by_contra r
    have e := (h u).1 (by simp [ub,r])
    exact e.elim ua ub
  · rintro rfl z
    by_cases h : z=u
    · subst z; simp [ua,ub]
    by_cases i : z=a
    · subst z; simp [ab,h]
    simp [h,i]

abbrev Pt := ℤ × ℤ
def a : Pt := (0,0)
def b : Pt := (1,0)
def near (z : Pt) : List Pt :=
  [(z.1-1,z.2),(z.1+1,z.2),(z.1,z.2-1),(z.1,z.2+1)]

def wing (allowed : Pt → Bool) (z other : Pt) :=
  (near z).filter (fun p => allowed p && p != other)

def dest (allowed : Pt → Bool) (x y : Pt) : List Pt :=
  let core := x :: y :: (wing allowed x y ++ wing allowed y x)
  ((wing allowed x y).bind near).filter (fun z => allowed z && !(core.contains z))

def squares (xs : List Pt) : ℕ :=
  xs.foldl (fun r z => r + xs.count z) 0

def rails (allowed : Pt → Bool) : ℕ :=
  (((wing allowed a b).bind near).filter (fun z => (wing allowed b a).contains z)).length

structure Stats where
  p : ℕ
  q : ℕ
  s : ℕ
  u : ℕ
  v : ℕ
  x : ℕ
  y : ℕ
  deriving DecidableEq

def stats (allowed : Pt → Bool) : Stats :=
  let l := dest allowed a b
  let r := dest allowed b a
  ⟨(wing allowed a b).length,(wing allowed b a).length,rails allowed,
   l.length,squares l,r.length,squares r⟩

noncomputable def patch (z : Stats) : Patch :=
  ⟨z.p,z.q,z.s,z.u,z.v,z.x,z.y⟩

def full (_ : Pt) := true

def partialL : List Pt := [a,b,(-1,-1),(-1,0),(0,-2),(0,-1),(0,1),(1,-1)]
def partialR : List Pt := [a,b,(-1,-1),(-1,0),(0,-1),(0,1),(1,-2),(1,-1)]

def edges (sites : List Pt) : List ℕ :=
  ((List.range sites.length).bind (fun i =>
    ((List.range sites.length).filter (fun j =>
      decide (i < j) && ((near (sites.getD i a)).contains (sites.getD j a))))
      |>.map (fun j => ((2^i+2^j)/2:ℕ))))

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem shell : stats full = ⟨3,3,2,7,11,7,11⟩ := by decide
theorem left_shape : stats partialL.contains = ⟨3,1,1,3,5,0,0⟩ := by decide
theorem right_shape : stats partialR.contains = ⟨3,1,1,2,4,1,1⟩ := by decide

theorem masks :
    edges partialL = Boundary188.L ∧ edges partialR = Boundary188.R := by
  decide

theorem direct (n : ℝ) :
    (patch (stats full)).Q n = 168*n^2+568*n+776 := by
  rw [shell]
  let g := patch ⟨3,3,2,7,11,7,11⟩
  have hp : g.p=3 := by norm_num [g,patch]
  have hq : g.q=3 := by norm_num [g,patch]
  have hs : g.s=2 := by norm_num [g,patch]
  rw [Patch.complete g hp hq hs]
  norm_num [g,patch,pair]
  ring

theorem from_bulk (g : Patch) (p : g.p=3) (q : g.q=3) (s : g.s=2)
    (e : Short188.a2 g 1 = (Box188.bulk 1 : ℝ))
    (f : Short188.a2 g 2 = (Box188.bulk 2 : ℝ)) (n : ℝ) :
    g.Q n = 168*n^2+568*n+776 := by
  rw [Box188.result.1] at e
  rw [Box188.result.2] at f
  apply Short188.bulk g p q s
  · simpa using e
  · simpa using f

theorem link :
    (patch (stats partialL.contains)).Q 0=184 ∧
    (patch (stats partialR.contains)).Q 0=160 := by
  rw [left_shape,right_shape]
  have hl : patch ⟨3,1,1,3,5,0,0⟩ = Short188.left := by norm_num [patch,Short188.left]
  have hr : patch ⟨3,1,1,2,4,1,1⟩ = Short188.right := by norm_num [patch,Short188.right]
  rw [hl,hr]
  exact Short188.examples

#print axioms orient
#print axioms common
#print axioms shell
#print axioms masks
#print axioms direct
#print axioms from_bulk
#print axioms link
end Walk188
