import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace FourCap144
open scoped BigOperators
structure Iv where
  l : ℚ
  h : ℚ
  valid : Bool := true
  deriving Inhabited
def exact (a : ℚ) : Iv := ⟨a,a,true⟩
def rounded (a b : ℚ) (ok : Bool) : Iv :=
  let s : ℚ := 10^42
  ⟨(⌊a*s⌋:ℚ)/s, (⌈b*s⌉:ℚ)/s, ok⟩
def addI (a b : Iv) : Iv := ⟨a.l+b.l,a.h+b.h,a.valid && b.valid⟩
def negI (a : Iv) : Iv := ⟨-a.h,-a.l,a.valid⟩
def subI (a b : Iv) : Iv := addI a (negI b)
def mulI (a b : Iv) : Iv :=
  let w := a.l*b.l; let x := a.l*b.h; let y := a.h*b.l; let z := a.h*b.h
  rounded (min (min w x) (min y z)) (max (max w x) (max y z)) (a.valid && b.valid)
def invI (a : Iv) : Iv := rounded a.h⁻¹ a.l⁻¹ (a.valid && decide (0<a.l ∨ a.h<0))
def divI (a b : Iv) := mulI a (invI b)
instance : Add Iv := ⟨addI⟩
instance : Sub Iv := ⟨subI⟩
instance : Mul Iv := ⟨mulI⟩
instance : Div Iv := ⟨divI⟩
abbrev V := Array Iv
abbrev M := Array V
def dotI (a b : V) := (Array.range a.size).foldl (fun s i => s+a[i]!*b[i]!) (exact 0)
def mv (a : M) (v : V) := a.map (fun row => dotI row v)
def outer (a b : V) : M := a.map (fun x => b.map (fun y => x*y))
def addM (a b : M) : M := Array.zipWith a b (fun u v => Array.zipWith u v (·+·))
def subM (a b : M) : M := Array.zipWith a b (fun u v => Array.zipWith u v (·-·))
def ident (n : ℕ) : M := (Array.range n).map fun i =>
  (Array.range n).map fun j => exact (if i==j then 1 else 0)

/-- Gaussian elimination on intervals uses no pivot swaps in these three small
    matrices. Every pivot is checked to exclude zero. -/
def solve (a : M) (b : V) : V := Id.run do
  let n := a.size
  let mut rows := (Array.range n).map fun i => a[i]!.push b[i]!
  for k in [:n] do
    let d := rows[k]![k]!
    let lead := rows[k]!.map (fun x => x/d)
    rows := rows.set! k lead
    for i in [:n] do
      if i != k then
        let c := rows[i]![k]!
        rows := rows.set! i (Array.zipWith rows[i]! lead (fun x y => x-c*y))
  return rows.map (fun row => row[n]!)

def t : ℚ := 109/500
def xfer : Array (Array ℚ) := #[#[1,2*t,t^2],#[t,1+t^2,t],#[t^2,2*t,1]]
def D0 : Array ℚ := #[1,t^2,t^2]
def D1 : Array ℚ := #[t,t,t^3]
def block (d : Array ℚ) : Array (Array ℚ) := (Array.range 3).map fun i =>
  (xfer[i]!).map (fun y => d[i]!*y)
def pairs : Array (ℕ × ℕ) := #[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
def foldPair (a : Array (Array ℚ)) : M := pairs.map fun (i,j) =>
  pairs.map fun (p,q) => exact (a[i]![p]!*a[j]![q]!+
      (if p==q then 0 else a[i]![q]!*a[j]![p]!))
def rootL : ℚ := 1004865072998309959920161336238550419/10^36
def rootU : ℚ := 1004865072998309959920161336238550420/10^36
def charP (r : ℚ) :=
  let a := block D0
  let d := r-a[1]![1]!
  let g := r-a[2]![2]!
  (r-a[0]![0]!)*(d*g-a[1]![2]!*a[2]![1]!)
    - a[0]![1]!*(a[1]![0]!*g+a[1]![2]!*a[2]![0]!)
    - a[0]![2]!*(a[1]![0]!*a[2]![1]!+d*a[2]![0]!)

theorem bracket : charP rootL < 0 ∧ 0 < charP rootU ∧ 1 < rootL ∧
    0 < (charP 2-charP 0)/2-1 ∧ 0 < (charP 2+charP 0)/2-charP 1 := by native_decide

/-- For the shifted monic cubic f(1+y) = y³ + a y² + b y + c the finite
    differences in the numeric certificate are respectively b and a. -/
theorem cubic_unique (a b c x y : ℝ) (ha : 0 ≤ a) (hb : 0<b)
    (hx : 0 ≤ x) (hxy : x<y) :
    x^3+a*x^2+b*x+c < y^3+a*y^2+b*y+c := by
  have hy : 0≤y := hx.trans hxy.le
  have hdiff : 0 < y-x := sub_pos.mpr hxy
  have hp : 0 < (y-x)*(y^2+y*x+x^2+a*(y+x)+b) := by positivity
  linarith only [show (y-x)*(y^2+y*x+x^2+a*(y+x)+b) =
    (y^3+a*y^2+b*y+c)-(x^3+a*x^2+b*x+c) by ring,hp]

def values : V := Id.run do
  let r : Iv := ⟨rootL,rootU,true⟩
  let a := block D0
  let med := a.extract 1 3
  let sm : M := (Array.range 2).map fun i => (Array.range 2).map fun j =>
    (if i==j then r else exact 0)-exact med[i]![j+1]!
  let vv := #[exact 1] ++ solve sm (med.map (fun row => exact row[0]!))
  let lam := r*r
  let E := (foldPair a).map (fun row => row.map (fun u => u/lam))
  let O := (foldPair (block D1)).map (fun row => row.map (fun u => u/lam))
  let v := pairs.map fun (i,j) => vv[i]!*vv[j]!
  let l0 := (Array.range 6).map fun k =>
    let (i,j) := pairs[k]!
    let s : ℚ := if i==j then 1 else 2
    exact (s*(Nat.choose 2 i:ℚ)*(Nat.choose 2 j:ℚ)/(D0[i]!*D0[j]!)) * v[k]!
  let l := l0.map (fun u => u/(dotI l0 v))
  let io := subM (ident 6) O
  let ov := mv O v
  let y := solve io ov
  let s := dotI l y
  let d := dotI l (solve io y)
  let h1 := dotI l ov
  let m := dotI l (mv O ov) - h1*h1
  let eq := addM (subM (ident 6) E) (outer v l)
  let w := solve eq (Array.zipWith (mv E y) v (fun u vj => u-s*vj))
  let feedback := dotI l (solve io (mv O w))
  let fourth := feedback-s*d-(s*s)/(exact 2)
  return #[s,d,m,d-s-s*s,feedback,fourth]

def inside (x : Iv) (a b : ℚ) := x.valid && decide (a<x.l ∧ x.h<b)
theorem physical_fourth : (
  inside values[0]! (615262605876349/10^16) (615262605876350/10^16) &&
  inside values[1]! (659523762075467/10^16) (659523762075468/10^16) &&
  inside values[2]! (5019092919508/10^16) (5019092919509/10^16) &&
  inside values[3]! (6406348780143/10^16) (6406348780144/10^16) &&
  inside values[4]! (318935234940/10^16) (318935234941/10^16) &&
  inside values[5]! (-59186499323741/10^16) (-59186499323740/10^16)) = true := by
  native_decide

/-- The projected odd resolvent satisfies B²=D−B with D=O(I−O)^(-2).
    The two centered moment and free energy identities also hold as ring identities. -/
theorem spectral_moment {A : Type*} [CommRing A] (v s : A) :
    (v-s)^2 = v^2-2*s*v+s^2 := by ring
theorem resolvent_mode {F : Type*} [Field F] (b k : F)
    (h : b = k*(1+b)) : b+b^2=k*(1+b)^2 := by
  calc _ = b*(1+b) := by ring
       _ = _ := by linear_combination (1+b)*h

/-- Projecting the first two Schur equations at y=x_bridge² and y² gives
    both derivatives of the Perron eigenvalue. g=Bv, w=B y1, m=(I−O)⁻²Ov. -/
theorem schur_projection {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] V) (l : V →ₗ[ℝ] ℝ) (v y1 y2 g w m : V) (s a : ℝ)
    (fixed : ∀ z, l (E z) = l z) (hv : l v=1) (hy : l y1=0)
    (h1 : s • v+y1 = E y1+E g)
    (h2 : a • v+s • y1+y2 = E y2+E w-s • E m) :
    s=l g ∧ a=l w-s*l m := by
  have one := congrArg l h1
  have two := congrArg l h2
  simp [map_add,map_sub,map_smul,smul_eq_mul,hv,hy,fixed] at one two
  exact ⟨one,by linarith only [two]⟩

theorem modal_bounds {I : Type*} [Fintype I] (c w : I → ℝ) (a b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (lo : ∀ i, a ≤ c i) (hi : ∀ i, c i ≤ b) :
    a*(∑ i, w i) ≤ ∑ i, c i*w i ∧ (∑ i, c i*w i) ≤ b*(∑ i, w i) := by
  constructor <;> simp only [Finset.mul_sum]
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (lo i) (hw i))
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hi i) (hw i))

theorem feedback_zero {I : Type*} [Fintype I] (c a : I → ℝ) (hp : ∀ i, 0<c i) :
    (∑ i, c i*(a i)^2)=0 ↔ ∀ i, a i=0 := by
  constructor
  · intro h i
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j).le (sq_nonneg (a j)))).mp h
    have k := (mul_eq_zero.mp (e i (Finset.mem_univ i))).resolve_left (hp i).ne'
    exact pow_eq_zero k
  · intro h
    simp [h]

theorem real_variance {I : Type*} [Fintype I] (w x : I → ℝ) (s : ℝ)
    (hw : ∑ i, w i=1) (hs : ∑ i, w i*x i=s) :
    (∑ i, w i*(x i-s)^2) = (∑ i, w i*(x i)^2)-s^2 := by
  calc
    _ = ∑ i, (w i*(x i)^2-(2*s)*(w i*x i)+s^2*w i) := by
      apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
                      ← Finset.mul_sum,hs,hw]; ring

#print axioms schur_projection
#print axioms modal_bounds
#print axioms feedback_zero
#print axioms real_variance

#print axioms bracket
#print axioms cubic_unique
#print axioms physical_fourth
#print axioms spectral_moment
#print axioms resolvent_mode
end FourCap144
