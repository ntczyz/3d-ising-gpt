import Closure188

/-! Short inputs for the degree-four cluster. n is the separation;
the two lowest positive entries require absolute orders six and eight only. -/
namespace Short188
open Closure188
noncomputable section

def ch4 (z : ℝ) := z*(z-1)*(z-2)*(z-3)/24
def ch3 (z : ℝ) := z*(z-1)*(z-2)/6
def core (p q s n : ℝ) :=
    -4-n+pair n
    + (p+q)*(-n-4*pair n+2*ch4 n)
    + (pair p + pair q)*(2*pair n+4*ch3 n+2*ch4 n)
    + p*q*(n+7*pair n+12*ch3 n+6*ch4 n)
    + s*(-2+12*pair n+16*ch3 n+6*ch4 n)

def outside (U V n : ℝ) :=
    U*ch4 (n+3)+(V-U)*(ch4 (n+4)-n-1)
def a2 (g : Patch) (n : ℝ) :=
    core g.p g.q g.s n + outside (g.u+g.x) (g.v+g.y) n

/-- Contributions indexed by the actual sets of leaves touched.
a0 ... a4 are the five small-core rows, in order root, one leaf,
two same, two opposite without rail, two opposite with rail. -/
def assemble (p q s a0 a1 a2s a2o a2r : ℝ) :=
    a0 + (p+q)*(a1-a0) + (pair p+pair q)*(a2s-2*a1+a0)
    + p*q*(a2o-2*a1+a0) + s*(a2r-a2o)

theorem cores (p q s : ℝ) :
    core p q s 1 = assemble p q s (-5) (-6) (-7) (-6) (-8) ∧
    core p q s 2 = assemble p q s (-5) (-11) (-15) (-8) 2 := by
  unfold core assemble ch3 ch4 pair
  constructor <;> ring

theorem complete (g : Patch) (p : g.p=3) (q : g.q=3) (s : g.s=2) :
    a2 g 1 + 6 = 3*(g.v+g.y) - 2*(g.u+g.x) ∧
    a2 g 2 - 72 = 12*(g.v+g.y) - 7*(g.u+g.x) := by
  unfold a2 core outside ch3 ch4 pair
  rw [p,q,s]
  constructor <;> ring

/-- Recover each aggregated second-shell statistic independently. -/
def lowU (c d : ℝ) := d-72-4*(c+6)
def lowV (c d : ℝ) := (2*(d-72)-7*(c+6))/3

theorem decode (g : Patch) (p : g.p=3) (q : g.q=3) (s : g.s=2)
    (c d : ℝ) (hc : c = a2 g 1) (hd : d = a2 g 2) :
    lowU c d = g.u+g.x ∧ lowV c d = g.v+g.y := by
  obtain ⟨h,k⟩ := complete g p q s
  unfold lowU lowV
  rw [hc,hd,h,k]
  constructor <;> ring

def predict (c d n : ℝ) :=
    584 + (n+3)*(-304+4*(lowV c d-lowU c d)) +
      pair (n+3)*(192+4*(lowV c d+lowU c d))

theorem all_n (g : Patch) (p : g.p=3) (q : g.q=3) (s : g.s=2)
    (c d : ℝ) (hc : c = a2 g 1) (hd : d = a2 g 2) (n : ℝ) :
    g.Q n = predict c d n := by
  obtain ⟨h,k⟩ := decode g p q s c d hc hd
  rw [Patch.complete g p q s,predict,h,k]
  ring

theorem only_two (g : Patch) (p : g.p=3) (q : g.q=3) (s : g.s=2)
    (c d : ℝ) (hc : c = a2 g 1) (hd : d = a2 g 2) :
    g.Q 0 = 16*d-56*c-1240 := by
  rw [all_n g p q s c d hc hd]
  unfold predict pair lowU lowV
  ring

theorem bulk (g : Patch) (p : g.p=3) (q : g.q=3) (s : g.s=2)
    (hc : a2 g 1 = 32) (hd : a2 g 2 = 238) (n : ℝ) :
    g.Q n = 168*n^2+568*n+776 := by
  rw [all_n g p q s 32 238 hc.symm hd.symm]
  unfold predict pair lowU lowV
  ring

/-- Uniform n recurrence and its exact forward increment. -/
theorem step (g : Patch) (n : ℝ) :
    g.Q (n+1) = g.Q n + g.Y+(n+3)*g.Z ∧
    g.Q (n+2) - 2*g.Q (n+1) + g.Q n = g.Z := by
  unfold Patch.Q pair
  constructor <;> ring

/-- With p=q the two aggregated variables suffice even if the core
is clipped. If p differs from q, retain the two sided statistics. -/
theorem missing (g h : Patch) (p : h.p=g.p) (q : h.q=g.q)
    (s : h.s=g.s) (u : h.u+h.x=g.u+g.x) (v : h.v+h.y=g.v+g.y) (n : ℝ) :
    g.Q n - h.Q n =
      4*(g.p-g.q)*((n+3)*(g.v-h.v-(g.u-h.u)) + pair (n+3)*(g.v-h.v)) := by
  have l : h.x=g.u+g.x-h.u := by rw [← u,add_sub_cancel_left]
  have r : h.y=g.v+g.y-h.v := by rw [← v,add_sub_cancel_left]
  unfold Patch.Q Patch.X Patch.Y Patch.Z Patch.dd Patch.ve Patch.gd
    Patch.AA Patch.LL Patch.GG Patch.pairs Patch.triples Patch.splitArms
    Patch.leftCorner Patch.rightCorner
  rw [p,q,s,l,r]
  ring

theorem scalar_gap (g h : Patch) (p : h.p=g.p) (q : h.q=g.q)
    (s : h.s=g.s) (u : h.u+h.x=g.u+g.x) (v : h.v+h.y=g.v+g.y) :
    g.Q 0 - h.Q 0 = 12*(g.p-g.q)*(2*(g.v-h.v)-(g.u-h.u)) := by
  rw [missing g h p q s u v 0]
  unfold pair
  ring

def left : Patch := ⟨3,1,1,3,5,0,0⟩
def right : Patch := ⟨3,1,1,2,4,1,1⟩

theorem ambiguity (n : ℝ) :
    a2 left n = a2 right n ∧ left.Q n - right.Q n = 8*pair (n+3) := by
  constructor
  · unfold a2
    simp only [left,right]
    ring
  · rw [missing left right rfl rfl rfl (by norm_num [left,right])
         (by norm_num [left,right])]
    simp only [left,right]
    ring

theorem examples : left.Q 0=184 ∧ right.Q 0=160 := by
  rw [Patch.zero_all,Patch.zero_all]
  norm_num [left,right,Patch.triples,Patch.leftCorner,Patch.rightCorner,pair,triple]

#print axioms cores
#print axioms complete
#print axioms decode
#print axioms all_n
#print axioms only_two
#print axioms bulk
#print axioms step
#print axioms missing
#print axioms scalar_gap
#print axioms ambiguity
#print axioms examples
end
end Short188
