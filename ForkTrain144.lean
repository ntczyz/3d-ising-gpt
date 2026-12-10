import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace ForkTrain144
structure Quad where
  a : ℚ
  b : ℚ
  deriving BEq,DecidableEq,Inhabited
def c (q : ℚ) : Quad := ⟨q,0⟩
instance : Add Quad := ⟨fun v w => ⟨v.a+w.a,v.b+w.b⟩⟩
instance : Sub Quad := ⟨fun v w => ⟨v.a-w.a,v.b-w.b⟩⟩
instance : Mul Quad := ⟨fun v w => ⟨v.a*w.a+97*v.b*w.b,v.a*w.b+v.b*w.a⟩⟩
def norm (v : Quad) := v.a^2-97*v.b^2
def inv (v : Quad) : Quad := ⟨v.a/norm v,-v.b/norm v⟩
instance : Div Quad := ⟨fun v w => v*inv w⟩
def eval (s : ℝ) (v : Quad) := (v.a:ℝ)+(v.b:ℝ)*s
theorem quadratic_mul (s : ℝ) (hs : s^2=97) (v w : Quad) :
    eval s (v*w)=eval s v*eval s w := by
  change ((v.a*w.a+97*v.b*w.b:ℚ):ℝ)+((v.a*w.b+v.b*w.a:ℚ):ℝ)*s=_
  unfold eval
  push_cast
  linear_combination -(v.b:ℝ)*w.b*hs

abbrev V := Array Quad
abbrev M := Array V
def zero := c 0
def one := c 1
def dot (a b : V) := (Array.range a.size).foldl (fun s i => s+a[i]!*b[i]!) zero
def mv (a : M) (b : V) := a.map (fun v => dot v b)
def scale (p : Quad) (v : V) := v.map (fun x => p*x)
def rows (a : M) (d : Array ℚ) : M := (Array.range a.size).map (fun i => scale (c d[i]!) a[i]!)
def X : M := #[#[one,c (2/3),c (1/9)],#[c (1/3),c (10/9),c (1/3)],#[c (1/9),c (2/3),one]]
def E := rows X #[1,1/9,1/9]
def O := rows X #[1/3,1/3,1/27]
def G := rows X #[1,2,1]
def ip (v w : V) := dot v (mv G w)
def ev : V := #[⟨44/81,4/81⟩,c (4/27),⟨44/81,-4/81⟩]
def od : V := #[⟨22/81,2/81⟩,c (16/81),⟨22/81,-2/81⟩]
def ve : M := #[#[⟨30,3⟩,⟨5/6,1/6⟩,one],#[c (-3/5),c (3/5),one],#[⟨30,-3⟩,⟨5/6,-1/6⟩,one]]
def vo : M := #[#[⟨10,1⟩,⟨47/6,5/6⟩,one],#[c (-15),c 9,one],#[⟨10,-1⟩,⟨47/6,-5/6⟩,one]]
def basisOK (a : M) (u : V) (w : M) := (Array.range 3).all fun j =>
  mv a w[j]! == scale u[j]! w[j]! && norm (ip w[j]! w[j]!) != 0
theorem true_spectra : basisOK E ev ve && basisOK O od vo = true := by native_decide

def b (k : ℕ) := ev[k]! / ev[0]!
def a (i : ℕ) := od[i]! / ev[0]!
def overlap (k i : ℕ) := ip ve[0]! vo[i]! * ip vo[i]! ve[k]! / ip vo[i]! vo[i]!
def s (k : ℕ) := (Array.range 3).foldl (fun acc i =>
  acc + overlap k i*(a i/(one-a i)+a i/(b k-a i))) zero
def amplitude (k : ℕ) := s k*s k/(ip ve[0]! ve[0]!*ip ve[k]! ve[k]!)
theorem actual_projections :
    amplitude 1=⟨1132576/267289,-6702560/25927033⟩ ∧
    amplitude 2=c (110592/2357003) ∧
    ((Array.range 3).all fun i =>
      norm (one-a i)!=0 && norm (b 1-a i)!=0 && norm (b 2-a i)!=0) = true := by native_decide

abbrev Poly := Array Quad
def pmul (u v : Poly) : Poly := Id.run do
  let mut w := Array.mkArray (u.size+v.size-1) zero
  for i in [:u.size] do
    for j in [:v.size] do w := w.set! (i+j) (w[i+j]!+u[i]!*v[j]!)
  return w
def termN (i : ℕ) : Poly := scale (overlap 2 i*a i) #[one,c (-2)*a i,b 2]
def termD (i : ℕ) : Poly := #[zero-a i,b 2+a i*a i,zero-a i*b 2]
def numerator : Poly := (Array.range 3).foldl (fun acc i =>
  let term := (Array.range 3).foldl (fun q j => if i=j then q else pmul q (termD j)) (termN i)
  Array.zipWith acc term (·+·)) (Array.mkArray 7 zero)
def quart : Poly := #[zero,⟨11809/72,1199/72⟩,⟨-5665/16,-575/16⟩,
   ⟨22345/144,2255/144⟩,⟨-165/8,-15/8⟩,one,zero]
theorem numerator_identity : numerator = scale numerator[5]! quart ∧ norm numerator[5]! ≠ 0 := by native_decide

noncomputable def Q (s z : ℝ) := z^4-(165+15*s)*z^3/8+(22345+2255*s)*z^2/144-
                        (5665+575*s)*z/16+(11809+1199*s)/72
theorem shifted (s y : ℝ) : 144*Q s (y+40) =
    144*y^4+(20070-270*s)*y^3+(1048345-30145*s)*y^2+
    (24344615-1120775*s)*y+6*(35382703-2312767*s) := by unfold Q; ring

theorem quartic_positive (s z : ℝ) (hs : s<10) (hz : 40≤z) : 0<Q s z := by
  have y : 0≤z-40 := by linarith
  have h3 : 0<20070-270*s := by linarith
  have h2 : 0<1048345-30145*s := by linarith
  have h1 : 0<24344615-1120775*s := by linarith
  have h0 : 0<35382703-2312767*s := by linarith
  have np : 0<144*(z-40)^4+(20070-270*s)*(z-40)^3+(1048345-30145*s)*(z-40)^2+
    (24344615-1120775*s)*(z-40)+6*(35382703-2312767*s) := by positivity
  rw [← shifted,sub_add_cancel] at np
  linarith

theorem rate_order (s : ℝ) (hs : 0<s) (hh : s^2=97) :
    let small := (109-11*s)/12
    let big := (11-s)/8
    let odd := (11-s)/6
    0<small ∧ small<3/40 ∧ small<big ∧ big<1 ∧ small/2<odd ∧ odd<1/2 ∧ s<10 := by
  have lo : 9848/1000<s := by nlinarith
  have hi : s<9849/1000 := by nlinarith
  dsimp
  exact ⟨by linarith only [hi],by linarith only [lo],by linarith only [lo],
         by linarith only [lo],by linarith only [lo],by linarith only [lo],by linarith only [hi]⟩

/-- Unique smallest dilation creates the furthest positive pole. -/
theorem separated (b c r : ℝ) (hb : 0<b) (hc : b<c) (hr : 0<r) :
    r<c*(r/b) := by
  rw [← mul_div_assoc,lt_div_iff hb]
  nlinarith only [mul_pos (sub_pos.mpr hc) hr]

open Filter Set
open scoped Topology
/-- The actual operator isolated at its outermost pole is A(z) f(bz)+H(z).
    The other terms H have a finite right limit there. -/
theorem pole_step (A f H : ℝ → ℝ) (b z₀ a c d : ℝ) (hb : 0<b)
    (hA : Tendsto A (𝓝[>] z₀) (𝓝 a))
    (hf : Tendsto (fun z => (z-b*z₀)*f z) (𝓝[>] (b*z₀)) (𝓝 c))
    (hH : Tendsto H (𝓝[>] z₀) (𝓝 d)) :
    Tendsto (fun z => (z-z₀)*(A z*f (b*z)+H z)) (𝓝[>] z₀) (𝓝 (a/b*c)) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] z₀) (𝓝 z₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have stretch : Tendsto (fun z : ℝ => b*z) (𝓝[>] z₀) (𝓝[>] (b*z₀)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_const_nhds.mul hz
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change b*z₀<b*y
      exact mul_lt_mul_of_pos_left (mem_Ioi.mp hy) hb
  have zeroLim : Tendsto (fun z : ℝ => z-z₀) (𝓝[>] z₀) (𝓝 0) := by
    simpa using hz.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ => z₀) (𝓝[>] z₀) (𝓝 z₀))
  have h := ((hA.div_const b).mul (hf.comp stretch)).add (zeroLim.mul hH)
  convert h using 1
  · ext z
    change (z-z₀)*(A z*f (b*z)+H z) = (A z/b)*((b*z-b*z₀)*f (b*z))+(z-z₀)*H z
    field_simp [hb.ne']; ring
  · simp

theorem all_residues (b : ℝ) (hb : 0<b) (hsmall : b<3/40)
    (A : ℝ → ℝ) (hA : ∀ x ≥ 40, A x ≠ 0) (c : ℕ → ℝ) (hc : c 0 ≠ 0)
    (step : ∀ n, c (n+1)=A (3/b^(n+1))/b*c n) : ∀ n, c n ≠ 0 := by
  intro n
  induction n with
  | zero => exact hc
  | succ n ih =>
    have h1 : b ≤ 1 := by linarith
    have p1 (k : ℕ) : b^k ≤ 1 := by
      induction k with
      | zero => simp
      | succ j h => rw [pow_succ]; calc
          _ ≤ 1*b := mul_le_mul_of_nonneg_right h hb.le
          _ ≤ 1 := by simpa using h1
    have small : b^(n+1) ≤ b := by
      rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right (p1 n) hb.le
    have loc : 40 ≤ 3/b^(n+1) := (le_div_iff (pow_pos hb _)).mpr (by linarith)
    rw [step]; exact mul_ne_zero (div_ne_zero (hA _ loc) hb.ne') ih

#print axioms pole_step
#print axioms all_residues

#print axioms quadratic_mul
#print axioms true_spectra
#print axioms actual_projections
#print axioms numerator_identity
#print axioms shifted
#print axioms quartic_positive
#print axioms rate_order
#print axioms separated
end ForkTrain144
