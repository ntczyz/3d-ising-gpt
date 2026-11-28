import Pole42

namespace Kink44
-- Jets in v=q² to degree two. Product is convolution modulo v³.
@[ext] structure Jet where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
def const (x : ℝ) : Jet := ⟨x,0,0⟩
instance : Add Jet := ⟨fun a b => ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2⟩⟩
instance : Neg Jet := ⟨fun a => ⟨-a.c0,-a.c1,-a.c2⟩⟩
instance : Sub Jet := ⟨fun a b => a+ -b⟩
instance : Mul Jet := ⟨fun a b =>
  ⟨a.c0*b.c0,a.c1*b.c0+a.c0*b.c1,a.c2*b.c0+a.c1*b.c1+a.c0*b.c2⟩⟩
@[simp] theorem add0 (x y : Jet) : (x+y).c0=x.c0+y.c0 := by rfl
@[simp] theorem sub0 (x y : Jet) : (x-y).c0=x.c0-y.c0 := by rfl
@[simp] theorem mul0 (x y : Jet) : (x*y).c0=x.c0*y.c0 := by rfl
@[simp] theorem add1 (x y : Jet) : (x+y).c1=x.c1+y.c1 := by rfl
@[simp] theorem sub1 (x y : Jet) : (x-y).c1=x.c1-y.c1 := by rfl
@[simp] theorem mul1 (x y : Jet) : (x*y).c1=x.c1*y.c0+x.c0*y.c1 := by rfl
@[simp] theorem add2 (x y : Jet) : (x+y).c2=x.c2+y.c2 := by rfl
@[simp] theorem sub2 (x y : Jet) : (x-y).c2=x.c2-y.c2 := by rfl
@[simp] theorem mul2 (x y : Jet) : (x*y).c2=x.c2*y.c0+x.c1*y.c1+x.c0*y.c2 := by rfl
def v : Jet := ⟨0,1,0⟩
def oneChar (b z : Jet) := (z-const 1)*(z-b)-b*v
def twoChar (b c z : Jet) :=
  z*z*z-(b*v+b+c+const 1)*z*z+
  (b*c+b+c-c*v*v-(b*c+b)*v)*z+b*c*(v-const 1)*(v-const 1)*(v-const 1)
-- Characteristic polynomial comes directly from det(zI-M) in the symmetric
-- subspace with rows (1,2q,q²),(bq,b(1+q²),bq),(cq²,2cq,c).
theorem two_det (b c q z : ℝ) :
 (z-1)*((z-b*(1+q^2))*(z-c)-(-b*q)*(-2*c*q)) -
 (-2*q)*((-b*q)*(z-c)-(-b*q)*(-c*q^2))+
 (-q^2)*((-b*q)*(-2*c*q)-(z-b*(1+q^2))*(-c*q^2)) =
 z^3-(b*q^2+b+c+1)*z^2+
 (b*c+b+c-c*q^4-(b*c+b)*q^2)*z+b*c*(q^2-1)^3 := by ring

noncomputable def a (b : ℝ) := b/(1-b)
noncomputable def w (b : ℝ) := -b^2/(1-b)^3
noncomputable def mix (b c : ℝ) := (1+b)*(c-b^2)/((1-b)^3*(1-c))
noncomputable def log2 (z : Jet) := z.c2-z.c1^2/2
noncomputable def oneRoot (b : ℝ) : Jet := ⟨1,a b,w b⟩
noncomputable def twoRoot (b c : ℝ) : Jet := ⟨1,2*a b,2*w b+(a b)^2+mix b c⟩
theorem one_jet (b : ℝ) (hb : 1-b≠0) :
    oneChar (const b) (oneRoot b) = const 0 := by
  unfold oneChar oneRoot a w
  apply Jet.ext
  all_goals simp [const,v] <;> field_simp [hb] <;> ring
theorem jet_coeff (b c k h : ℝ) :
    twoChar (const b) (const c) ⟨1,k,h⟩ =
    ⟨0, (1-b)*(1-c)*k-2*b*(1-c),
    (1-b)*(1-c)*h+(2-b-c)*k^2-(3*b+b*c)*k-c-3*b*c⟩ := by
  unfold twoChar
  apply Jet.ext <;> simp [const,v] <;> ring
theorem two_jet (b c : ℝ) (hb : 1-b≠0) (hc : 1-c≠0) :
    twoChar (const b) (const c) (twoRoot b c) = const 0 := by
  unfold twoRoot
  rw [jet_coeff]
  apply Jet.ext
  · rfl
  · change (1-b)*(1-c)*(2*a b)-2*b*(1-c)=0
    unfold a
    field_simp [hb];ring
  · change (1-b)*(1-c)*(2*w b+(a b)^2+mix b c)+(2-b-c)*(2*a b)^2-(3*b+b*c)*(2*a b)-c-3*b*c=0
    unfold a w mix
    field_simp [hb,hc];ring
theorem connected (b c : ℝ) : log2 (twoRoot b c)-2*log2 (oneRoot b)=mix b c := by
  unfold log2 twoRoot oneRoot
  ring
end Kink44

