import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FK25Moving

@[ext] structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def plus (u v : V) : V := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def sc (f : ℝ) (v : V) : V := ⟨f*v.x,f*v.y,f*v.z⟩
def had (u v : V) : V := ⟨u.x*v.x,u.y*v.y,u.z*v.z⟩
def dot (u v : V) := u.x*v.x+u.y*v.y+u.z*v.z
def B (c v : V) : V := ⟨v.x+c.z*v.y+c.y*v.z,c.z*v.x+v.y+c.x*v.z,c.y*v.x+c.x*v.y+v.z⟩
def T (c r : V) (p : ℝ × V) : ℝ × V :=
  (p.1+dot c (had r p.2),plus (sc p.1 c) (B c (had r p.2)))
def liftV (c : V) (p : ℝ × ℝ) := (p.1,sc p.2 c)

theorem localCriterion (c r v : V) (g : ℝ) (h : B c (had r v)=sc g c)
    (p : ℝ × ℝ) : T c r (liftV v p)=liftV c
       (p.1+p.2*dot c (had r v),p.1+g*p.2) := by
  have hx:=congrArg V.x h
  have hy:=congrArg V.y h
  have hz:=congrArg V.z h
  apply Prod.ext
  · simp [T,liftV,dot,had,sc]; ring
  · ext <;> simp [T,liftV,sc,plus,B,had] at * <;> nlinarith only [hx,hy,hz,
      congrArg (fun u : ℝ => p.2*u) hx,congrArg (fun u : ℝ => p.2*u) hy,
      congrArg (fun u : ℝ => p.2*u) hz]

def L (a : ℝ) := 1+2*a+2*a^2
def D (a : ℝ) := L a+2*a^3
def W (a : ℝ) := a^2*L a+2*a^4
inductive Axis | x | y | z
def axis : Axis → ℝ → ℝ → V
  | .x,u,v => ⟨u,v,v⟩
  | .y,u,v => ⟨v,u,v⟩
  | .z,u,v => ⟨v,v,u⟩
def c (a : ℝ) (i : Axis) := axis i a (a^2)
def z (a : ℝ) (i : Axis) := axis i (a*L a) (a^2)
noncomputable def ratio (k : ℝ) (u v : V) : V := ⟨k*u.x/v.x,k*u.y/v.y,k*u.z/v.z⟩
def M (a k : ℝ) (p : ℝ × ℝ) := (p.1+k*W a*p.2,p.1+k*D a*p.2)

theorem axisEigen (a : ℝ) (i : Axis) :
    B (c a i) (z a i)=sc (D a) (c a i) ∧ dot (c a i) (z a i)=W a := by
  cases i <;> constructor <;> first
    | (ext <;> simp [c,z,axis,L,D,W,B,sc] <;> ring)
    | (simp [c,z,axis,L,D,W,dot]; ring)

theorem movingStep (a k : ℝ) (ha : a≠0) (i j : Axis) (p : ℝ × ℝ) :
    T (c a i) (ratio k (z a i) (c a j)) (liftV (c a j) p)=liftV (c a i) (M a k p) := by
  have scale : had (ratio k (z a i) (c a j)) (c a j)=sc k (z a i) := by
    cases j <;> ext <;> simp [c,axis,had,sc,ratio,ha]
  have e:=axisEigen a i
  have lin : ∀ u v, B u (sc k v)=sc k (B u v) := by
    intro u v; ext <;> simp [B,sc] <;> ring
  have ds : ∀ u v, dot u (sc k v)=k*dot u v := by
    intro u v; simp [dot,sc]; ring
  have h : B (c a i) (had (ratio k (z a i) (c a j)) (c a j)) =
      sc (k*D a) (c a i) := by
    rw [scale,lin,e.1]
    ext <;> simp [sc] <;> ring
  rw [localCriterion _ _ _ _ h,scale,ds,e.2]
  unfold M
  congr 2; ring

noncomputable def full (a k : ℝ) : List Axis → (Axis → (ℝ × ℝ) → ℝ × V)
  | [] => fun j p => liftV (c a j) p
  | i::rest => fun j p =>
    T (c a i) (ratio k (z a i) (c a (rest.headD j))) (full a k rest j p)

theorem everyWord (a k : ℝ) (ha : a≠0) (word : List Axis) (j : Axis) (p : ℝ × ℝ) :
    full a k word j p = liftV (c a (word.headD j)) (word.foldr (fun _ q => M a k q) p) := by
  induction word with
  | nil => rfl
  | cons i rest ih => simp [full,ih,movingStep a k ha]

def dv (a b c : V) := a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x)
def row (a k : ℝ) (i : Axis) : V :=
  ⟨k*dot (z a i) (c a .x),k*dot (z a i) (c a .y),k*dot (z a i) (c a .z)⟩

theorem uncompensatedMinor (a k : ℝ) :
    dv (row a k .x) (row a k .y) (row a k .z) =
    k^3*(a*L a-a^2)^2*(a*L a+2*a^2)*(a-a^2)^2*(a+2*a^2) := by
  simp [dv,row,dot,c,z,axis]
  ring

end FK25Moving

namespace FK25Moving
def untreated (a k : ℝ) (i : Axis) := T (c a i) (axis i (k*L a) k)
def vac : ℝ × V := (1,⟨0,0,0⟩)

theorem unequalOrder (a k : ℝ) :
    (untreated a k .x (untreated a k .x (untreated a k .y vac))).1 -
    (untreated a k .x (untreated a k .y (untreated a k .x vac))).1 =
    a^2*k*(1-a)*(2*a^2+a+1)*(1-k+2*k*a^2*(1+a)^2) := by
  simp [untreated,T,c,axis,L,dot,had,plus,sc,B,vac]
  ring

theorem uncompensatedPositive (a k : ℝ) (ha : 0<a) (hl : a<1) (hk : 0<k) :
    0 < dv (row a k .x) (row a k .y) (row a k .z) := by
  rw [uncompensatedMinor]
  have h₁ : 0 < a-a^2 := by nlinarith [mul_pos ha (sub_pos.mpr hl)]
  have lx : 0 < a*L a-a^2 := by unfold L; nlinarith [sq_nonneg a, mul_pos ha (sq_pos_of_pos ha)]
  have h₂ : 0<L a := by unfold L; positivity
  positivity

theorem attenuated (t : ℝ) (ht : 0<t) (n : Nat) :
    t^n/L (t^2)<t^n := by
  have hx : 1<L (t^2) := by unfold L; nlinarith [sq_pos_of_pos ht,sq_nonneg (t^2)]
  apply (div_lt_iff (by linarith : 0<L (t^2))).2
  have h:=mul_lt_mul_of_pos_left hx (pow_pos ht n)
  simpa using h
end FK25Moving

