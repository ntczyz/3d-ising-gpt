import Walk188

/-! One absolute coefficient, [t^6] c_1, suffices for a complete first
shell. In fact the bulk value 32 forces the extremal two-shell geometry
among all free induced square-lattice sections. -/
namespace One188
open Closure188
noncomputable section

def single (a : ℤ) := (a+6).toNat % 8
def twice (a : ℤ) := (a+6).toNat / 8
def value (a : ℤ) (n : ℝ) :=
  584 + (n+3)*(-304+8*(twice a:ℝ)) +
    pair (n+3)*(192+8*(single a:ℝ)+24*(twice a:ℝ))

theorem read (a : ℤ) (s d : ℕ) (hs : s≤6)
    (h : a+6=(s:ℤ)+8*d) :
    single a = s ∧ twice a = d := by
  have he : a+6 = ((s+8*d:ℕ):ℤ) := by push_cast; exact h
  unfold single twice
  rw [he,Int.toNat_natCast]
  omega

theorem recover (g : Patch) (hp : g.p=3) (hq : g.q=3) (hr : g.s=2)
    (s d : ℕ) (hs : s≤6)
    (hu : g.u+g.x=(s:ℝ)+2*d) (hv : g.v+g.y=(s:ℝ)+4*d)
    (a : ℤ) (h : Short188.a2 g 1 = a) (n : ℝ) :
    g.Q n = value a n ∧ Short188.a2 g 2 = 72+5*(single a:ℝ)+34*(twice a:ℝ) := by
  obtain ⟨e,f⟩ := Short188.complete g hp hq hr
  rw [h,hu,hv] at e
  have t : (a:ℝ)+6=(s:ℝ)+8*d := by rw [e]; ring
  have r : a+6=(s:ℤ)+8*d := by exact_mod_cast t
  obtain ⟨u,v⟩ := read a s d hs r
  rw [g.complete hp hq hr,show g.v+g.y-g.u-g.x=g.v+g.y-(g.u+g.x) by ring,
      show g.u+g.x+g.v+g.y=g.u+g.x+(g.v+g.y) by ring,hv,hu,value,u,v]
  rw [hv,hu] at f
  constructor
  · ring
  · rw [← sub_add_cancel (Short188.a2 g 2) 72, f]
    ring

/-- For one root, a is the axial spoke. b,c are the two side spokes.
u counts available outer paths, d counts distinct double destinations. -/
structure Side where
  p : ℕ
  u : ℕ
  d : ℕ
  cap : p ≤ 3
  paths : u ≤ 2*p+1
  corners : 3*d ≤ 2*p

theorem localBounds (a b c u d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h1 : u ≤ a+b+c+(a+b)+(a+c))
    (h2 : d ≤ a*(b+c)) :
    a+b+c ≤ 3 ∧ u ≤ 2*(a+b+c)+1 ∧ 3*d ≤ 2*(a+b+c) := by
  rcases (show a=0 ∨ a=1 by omega) with h|h <;> rw [h] at h2 <;>
    simp only [zero_mul,one_mul] at h2 <;> omega

def input (l r : Side) (s : ℕ) : ℤ :=
  -5-(l.p:ℤ)-r.p+(l.p*r.p:ℕ)-2*s+l.u+r.u+6*((l.d:ℤ)+r.d)

theorem extremal (l r : Side) (s : ℕ) (rails : l.p=3 → r.p=3 → s=2) :
    input l r s ≤ 32 ∧
    (input l r s = 32 →
     l.p=3 ∧ r.p=3 ∧ s=2 ∧ l.u=7 ∧ r.u=7 ∧ l.d=2 ∧ r.d=2) := by
  have a := l.cap
  have b := r.cap
  have c := l.paths
  have d := r.paths
  have e := l.corners
  have f := r.corners
  unfold input
  by_cases p : l.p=3
  · by_cases q : r.p=3
    · have t := rails p q
      rw [p,q]
      omega
    · have t : l.p*r.p ≤ 6 := Nat.mul_le_mul a (by omega : r.p≤2)
      omega
  · have t : l.p*r.p ≤ 6 := Nat.mul_le_mul (by omega : l.p≤2) b
    omega

def toPatch (l r : Side) (s : ℕ) : Patch :=
  ⟨l.p,r.p,s,l.u,(l.u:ℝ)+2*l.d,r.u,(r.u:ℝ)+2*r.d⟩

theorem correspondence (l r : Side) (s : ℕ) :
    Short188.a2 (toPatch l r s) 1 = (input l r s:ℝ) := by
  unfold Short188.a2 Short188.core Short188.outside Short188.ch4 Short188.ch3 pair
  simp only [toPatch,input]
  push_cast
  ring

theorem force (l r : Side) (s : ℕ) (rails : l.p=3 → r.p=3 → s=2)
    (h : Short188.a2 (toPatch l r s) 1 = 32) (n : ℝ) :
    (toPatch l r s).Q n = 168*n^2+568*n+776 ∧
    Short188.a2 (toPatch l r s) 2 = 238 := by
  rw [correspondence] at h
  have hi : input l r s = 32 := by exact_mod_cast h
  obtain ⟨p,q,k,u,x,d,j⟩ := (extremal l r s rails).2 hi
  have eq : toPatch l r s = Walk188.patch (Walk188.stats Walk188.full) := by
    rw [Walk188.shell]
    norm_num [toPatch,Walk188.patch,p,q,k,u,x,d,j]
  rw [eq,Walk188.direct,Walk188.shell]
  norm_num [Walk188.patch,Short188.a2,Short188.core,Short188.outside,
    pair,Short188.ch3,Short188.ch4]

theorem one_box_input (l r : Side) (s : ℕ) (rails : l.p=3 → r.p=3 → s=2)
    (h : Short188.a2 (toPatch l r s) 1 = (Box188.bulk 1:ℝ)) (n : ℝ) :
    (toPatch l r s).Q n = 168*n^2+568*n+776 ∧
    Short188.a2 (toPatch l r s) 2 = 238 := by
  rw [Box188.result.1] at h
  exact force l r s rails (by simpa using h) n

#print axioms read
#print axioms recover
#print axioms localBounds
#print axioms extremal
#print axioms correspondence
#print axioms force
#print axioms one_box_input
end
end One188
