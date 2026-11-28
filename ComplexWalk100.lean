import ZeroFree99
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
namespace ComplexWalk100
noncomputable section
open scoped BigOperators
variable {F : Type*} [NormedField F]

-- M = 1+2000v⁴. The free choice of M tending to one prevents exponential-in-d losses.
def M (v : ℝ) := 1+2000*v^4
theorem size_M (v : ℝ) (h : 0≤v) (small : v≤1/32) : 1≤M v ∧ M v≤1+v ∧ M v≤9/8 := by
 have cu:=pow_le_pow_left h small 3
 norm_num at cu
 have hh:=mul_le_mul_of_nonneg_left cu h
 unfold M
 constructor
 · linarith [pow_nonneg h 4]
 constructor <;> nlinarith
theorem polymer_budget (v : ℝ) (h : 0≤v) (small : v≤1/32) :
  0<1-5*v*M v ∧ 750*(v*M v)^4/(1-5*v*M v)≤M v-1 := by
 obtain ⟨lo,_,hi⟩:=size_M v h small
 have vm:=mul_le_mul small hi (by linarith) (by norm_num : (0:ℝ)≤1/32)
 have pos : 0<1-5*v*M v := by nlinarith
 refine ⟨pos,(div_le_iff pos).2 ?_⟩
 have pm:=pow_le_pow_left (by linarith : 0≤M v) hi 4
 have cost : 750*(M v)^4 ≤ 2000*(1-5*v*M v) := by nlinarith
 have hh:=mul_le_mul_of_nonneg_left cost (pow_nonneg h 4)
 rw [mul_pow]
 change 750*(v^4*(M v)^4) ≤ ((1+2000*v^4)-1)*(1-5*v*M v)
 linarith only [hh]
theorem inverse_close (E : F) (m : ℝ) (hm : 1≤m) (small : ‖E‖*m≤m-1) :
 ‖(1+E)⁻¹-1‖ ≤ m-1 := by
 obtain ⟨_,nz,hr⟩:=ZeroFree99.norm_step E m hm small
 have eq : (1+E)⁻¹-1 = -E*(1+E)⁻¹ := by field_simp [nz]
 rw [eq,norm_mul,norm_neg]
 exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans small
theorem product_distance (ε : ℝ) (_hε : 0≤ε) (n : Nat) (r : Nat → F)
  (hr : ∀ i<n, ‖r i-1‖≤ε) :
   ‖(∏ i∈Finset.range n,r i)-1‖ ≤ (1+ε)^n-1 := by
 induction n with
 | zero => simp
 | succ n ih =>
  let p:=∏ i∈Finset.range n,r i
  have old : ‖p-1‖≤(1+ε)^n-1 := ih (fun i hi =>hr i (by omega))
  have cur:=hr n (by omega)
  have tr:=norm_add_le (r n-1) (1:F)
  simp only [sub_add_cancel,norm_one] at tr
  have nr : ‖r n‖≤1+ε := by linarith
  rw [Finset.prod_range_succ]
  change ‖p*r n-1‖ ≤ _
  rw [show p*r n-1=(p-1)*r n+(r n-1) by ring]
  calc
   _ ≤ ‖(p-1)*r n‖+‖r n-1‖ := norm_add_le _ _
   _ ≤ ((1+ε)^n-1)*(1+ε)+ε := by
    rw [norm_mul]
    exact add_le_add (mul_le_mul old nr (norm_nonneg _) (by linarith [norm_nonneg (p-1)])) cur
   _ = _ := by rw [pow_succ]; ring
theorem power_loss (ε : ℝ) (h : 0≤ε) (n : Nat) :
 (1+ε)^n-1≤(n:ℝ)*ε*(1+ε)^n := by
 induction n with
 | zero => simp
 | succ n ih =>
  have p : 1≤(1+ε)^(n+1) := one_le_pow_of_one_le (by linarith) _
  have e:=mul_le_mul_of_nonneg_left p h
  have old:=mul_le_mul_of_nonneg_right ih (by linarith : 0≤1+ε)
  rw [pow_succ] at e ⊢
  push_cast
  linarith only [old,e]
theorem path_deletions (ε : ℝ) (hε : 0≤ε) (n : Nat) (z : Nat → F)
    (hn : ∀ i≤n,z i≠0) (hr : ∀ i<n, ‖z (i+1)/z i-1‖≤ε) :
    ‖z n/z 0-1‖≤(n:ℝ)*ε*(1+ε)^n := by
 have telescope : (∏ i∈Finset.range n,z (i+1)/z i)=z n/z 0 := by
  induction n with
  | zero => simp [hn 0 (by omega)]
  | succ n ih =>
   rw [Finset.prod_range_succ,ih (fun i hi => hn i (by omega)) (fun i hi =>hr i (by omega))]
   field_simp [hn 0 (by omega),hn n (by omega)]
   ring
 rw [←telescope]
 exact (product_distance ε hε n _ hr).trans (power_loss ε hε n)

def w (v : ℝ) := v*M v
def b (v : ℝ) := w v/(1-8*w v)
def H (v : ℝ) := M v/((1-8*w v)*(1-4*(b v)^2))
theorem majorant (v : ℝ) (lo : 0≤v) (small : v≤1/32) :
 0≤b v ∧ 0<1-8*w v ∧ 0<1-4*(b v)^2 ∧ 0≤H v ∧ H v≤1+20*v := by
 obtain ⟨m0,m1,m9⟩:=size_M v lo small
 have w0 : 0≤w v := mul_nonneg lo (by linarith)
 have w1 : w v≤(9/8)*v := by unfold w; linarith only [mul_le_mul_of_nonneg_left m9 lo]
 have dom : 0<1-8*w v := by linarith
 have b0 : 0≤b v := div_nonneg w0 dom.le
 have b2 : b v≤2*v := by
  apply (div_le_iff dom).2
  have h:=mul_le_mul_of_nonneg_left small w0
  nlinarith
 have sq:=pow_le_pow_left b0 b2 2
 have bnd : 4*(b v)^2≤v/2 := by nlinarith [mul_le_mul_of_nonneg_left small lo]
 have cpos : 0<1-4*(b v)^2 := by linarith
 have ab : (1-9*v)*(1-v/2)≤(1-8*w v)*(1-4*(b v)^2) :=
  mul_le_mul (by linarith) (by linarith) (by linarith) dom.le
 have simple : 1-10*v ≤ (1-8*w v)*(1-4*(b v)^2) := by nlinarith [sq_nonneg v]
 have lhs : M v ≤ (1+20*v)*(1-10*v) := by
  have h:=mul_le_mul_of_nonneg_left small lo
  nlinarith
 refine ⟨b0,dom,cpos,div_nonneg (by linarith) (mul_nonneg dom.le cpos.le),?_⟩
 exact (div_le_iff (mul_pos dom cpos)).2 (lhs.trans (mul_le_mul_of_nonneg_left simple (by linarith)))
theorem bounded_ball (v B : ℝ) (d : Nat) (hv : 0≤v) (small : v≤1/32) (ball : (d:ℝ)*v≤B) :
 (H v)^(d+1)≤2*Real.exp (20*B) := by
 obtain ⟨_,_,_,hp,hu⟩:=majorant v hv small
 have hb : H v≤Real.exp (20*v) := hu.trans (by simpa [add_comm] using Real.add_one_le_exp (20*v))
 have pow := pow_le_pow_left hp hb d
 rw [←Real.exp_nat_mul] at pow
 have eb : Real.exp ((d:ℝ)*(20*v))≤Real.exp (20*B) := Real.exp_le_exp.mpr (by linarith)
 rw [pow_succ,mul_comm]
 exact mul_le_mul (by linarith) (pow.trans eb) (pow_nonneg hp _) (by norm_num)
def tilt (v : ℝ) := v*(1+10000*v^4)
def Q (t : ℝ) := 12*t^4+18750*t^6/(1-5*t)
theorem inflation (v : ℝ) (lo : 0≤v) (small : v≤1/64) :
 0≤tilt v ∧ tilt v≤1/32 ∧ 0≤Q (tilt v) ∧ Q (tilt v)≤1000*v^4 ∧
 0<1-Q (tilt v) ∧ v*M v≤tilt v*(1-Q (tilt v)) := by
 have pow4:=pow_le_pow_left lo small 4
 norm_num at pow4
 have t0 : 0≤tilt v := by unfold tilt; positivity
 have t2 : tilt v≤2*v := by
  unfold tilt
  have hi : 1+10000*v^4≤2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hi lo]
 have ts : tilt v≤1/32 := by linarith
 have dpos : 0<1-5*tilt v := by linarith
 have s2:=pow_le_pow_left t0 ts 2
 have factor : 18750*(tilt v)^2/(1-5*tilt v)≤40 := by
  apply (div_le_iff dpos).2
  norm_num at s2
  linarith
 have Qform : Q (tilt v)=(tilt v)^4*(12+18750*(tilt v)^2/(1-5*tilt v)) := by
  unfold Q
  ring
 have q0 : 0≤Q (tilt v) := by rw [Qform]; positivity
 have q4 : Q (tilt v)≤1000*v^4 := by
  rw [Qform]
  have h1:=mul_le_mul_of_nonneg_left (show 12+18750*(tilt v)^2/(1-5*tilt v)≤52 by linarith) (pow_nonneg t0 4)
  have h2:=pow_le_pow_left t0 t2 4
  nlinarith [pow_nonneg lo 4]
 have gap : 0<1-Q (tilt v) := by linarith
 have pr:=mul_le_mul_of_nonneg_left q4 t0
 have cap := mul_le_mul_of_nonneg_left pow4 (pow_nonneg lo 4)
 have scalar : M v≤(1+10000*v^4)*(1-1000*v^4) := by
  unfold M
  nlinarith [pow_nonneg lo 4]
 have m:=mul_le_mul_of_nonneg_left scalar lo
 exact ⟨t0,ts,q0,q4,gap,by dsimp [tilt] at pr ⊢; linarith only [pr,m]⟩

-- Compare a connected source component, with k edges and h≤k+1 vertices,
-- against the physical real-tilt term, including its real deletion probability.
theorem dominate_component (v t m θ r : ℝ) (k h : Nat)
 (hv : 0≤v) (_ht : 0≤t) (hθ : 0<θ) (hm : θ≤m) (inflate : v*m≤t*θ)
 (verts : h≤k+1) (avoid : θ^h≤r) :
 v^k*m^h≤(m/θ)*t^k*r := by
 let q:=m/θ
 have q1 : 1≤q := (one_le_div hθ).2 hm
 have vq : v*q≤t := by dsimp [q]; rw [←mul_div_assoc]; exact (div_le_iff hθ).2 inflate
 have hm' : m=q*θ := by dsimp [q]; field_simp
 have re:=mul_le_mul (pow_le_pow_right q1 verts) avoid (pow_nonneg hθ.le h) (by positivity)
 calc
  _ = v^k*(q^h*θ^h) := by nth_rw 1 [hm']; rw [mul_pow]
  _ ≤ v^k*(q^(k+1)*r) := mul_le_mul_of_nonneg_left re (pow_nonneg hv k)
  _ = q*(v*q)^k*r := by rw [pow_succ,mul_pow]; ring
  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left (mul_nonneg hv (by linarith)) vq k) (by linarith : 0≤q)) (le_trans (pow_nonneg hθ.le h) avoid)
end
end ComplexWalk100



