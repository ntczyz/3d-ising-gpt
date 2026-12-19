/-
Independent check of the critical-temperature bound and limiting construction.
In particular see Audit228.sharp, regularBelow and criticalRecovery.
Use Lean and Mathlib 4.8.0. First compile IsingPressure.lean with
-o IsingPressure.olean and place that directory on LEAN_PATH.
-/
import IsingPressure
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/- Ordered228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

def physicalMom (K : ℝ) := table (exp (-2*K))

theorem momentZero (K:ℝ) : physicalMom K 0=1 := by
  simp [physicalMom,table,foldCoeff]

theorem momentMono (K:ℝ) (hK:0≤K) : Antitone (physicalMom K) := by
  intro i j h
  obtain ⟨a,b⟩ := tempRange K hK
  obtain ⟨r,e,u,z,_⟩ := torSplit (2*j+3) _ a b (by omega)
  unfold physicalMom
  rw [←stableTable _ _ a b r e u i (by omega),←stableTable _ _ a b r e u j (by omega)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  exact fun k _=>pow_le_pow_of_le_one (z k).1 (z k).2.le h

theorem momentIcc (K:ℝ) (hK:0≤K) (n:ℕ) : physicalMom K n∈Set.Icc 0 1 := by
  refine ⟨?_,(momentMono _ hK (Nat.zero_le _)).trans_eq (momentZero K)⟩
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h,momentZero];exact zero_le_one
  obtain ⟨a,b⟩ := tempRange K hK
  exact (boundedTable _ a b n h).1

def magneticSeries (m:ℕ→ℝ) (w:ℝ) := ∑' k,m k*w^k

theorem magSummable (m:ℕ→ℝ) (hm:∀ k,m k∈Set.Icc 0 1) (w:ℝ) (hw:w∈Set.Ico 0 1) :
    Summable (fun k=>m k*w^k) :=
  Summable.of_nonneg_of_le (fun k=>mul_nonneg (hm k).1 (pow_nonneg hw.1 k))
    (fun k=>mul_le_of_le_one_left (pow_nonneg hw.1 _) (hm k).2)
    (summable_geometric_of_lt_one hw.1 hw.2)

#print axioms momentMono
#print axioms momentZero
#print axioms momentIcc
#print axioms magSummable

end Audit228
end
end

/- Mag228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem magSlope (m:ℕ→ℝ) (hm:∀ k,m k∈Set.Icc 0 1) (bm:bounded m)
    (w:ℝ) (hw:w∈Set.Ioo 0 1) :
    HasDerivAt (fun t=>∑' k,term m t k) (∑' k,m (k+1)*w^k/2) w := by
  let r := (1+w)/2
  have hr : 0<r := by dsimp [r];linarith only [hw.1]
  have lt : r<1 := by dsimp [r];linarith only [hw.2]
  have hw' : w∈Set.Ioo 0 r := ⟨hw.1,by dsimp [r];linarith only [hw.2]⟩
  refine hasDerivAt_tsum_of_isPreconnected (g:=fun k t=>term m t k)
    (g':=fun k t=>m (k+1)*t^k/2) (summable_geometric_of_lt_one hr.le lt)
    (isOpen_Ioo (a:=(0:ℝ)) (b:=r)) isPreconnected_Ioo ?_ ?_ hw'
      (momentSeries _ _ bm ⟨hw.1.le,hw.2.le⟩) hw'
  · intro k x _
    have d := ((((hasDerivAt_id' x).pow (k+1)).const_mul (m (k+1))).div_const
      (2*((k:ℝ)+1)))
    unfold term
    convert d using 1
    simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_one]
    field_simp
    ring
  · intro k x hx
    have a := mul_nonneg (hm (k+1)).1 (pow_nonneg hx.1.le k)
    rw [Real.norm_of_nonneg (div_nonneg a (by norm_num))]
    exact (div_le_self a (by norm_num)).trans
      ((mul_le_of_le_one_left (pow_nonneg hx.1.le k) (hm (k+1)).2).trans
        (pow_le_pow_left hx.1.le hx.2.le _))

theorem magShift (m:ℕ→ℝ) (hm:∀ k,m k∈Set.Icc 0 1) (mz:m 0=1)
    (w:ℝ) (hw:w∈Set.Ico 0 1) :
    magneticSeries m w=1+2*w*(∑' k,m (k+1)*w^k/2) := by
  rw [magneticSeries,tsum_eq_zero_add (magSummable _ hm _ hw),mz,pow_zero,mul_one,
    ←tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [pow_succ]
  ring

theorem fieldRange (h:ℝ) (hh:0<h) : 1/cosh h^2∈Set.Ioo 0 1 := by
  have b := sinh_pos_iff.mpr hh
  have c : 1<cosh h^2 := by nlinarith only [cosh_sq_sub_sinh_sq h,b]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr c⟩

theorem pressureDerivative (K h:ℝ) (k:0≤K) (hh:0<h) :
    HasDerivAt (pressure K) (tanh h*magneticSeries (physicalMom K) (1/cosh h^2)) h := by
  have a := hasDerivAt_cosh h
  have b := ((a.const_mul 2).log (by positivity)).const_add (3*K)
  have t : HasDerivAt (fun x=>1/cosh x^2) (-(2*cosh h*sinh h)/(cosh h^2)^2) h := by
    simpa only [one_div,Nat.cast_ofNat,Nat.reduceSub,pow_one] using
      (a.pow 2).inv (by positivity)
  have w := fieldRange h hh
  obtain ⟨u,v⟩ := tempRange _ k
  have d := magSlope _ (momentIcc _ k) (boundedTable _ u v) _ w
  have s := b.sub (d.comp h t)
  rw [tanh_eq_sinh_div_cosh,magShift _ (momentIcc _ k) (momentZero _) _ ⟨w.1.le,w.2⟩]
  convert s using 1
  field_simp
  ring

#print axioms magSlope
#print axioms magShift
#print axioms pressureDerivative

end Audit228
end
end

/- Convex228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem cumulantConvex {I:Type} [Fintype I] [Nonempty I] (A B:I→ℝ) :
    ConvexOn ℝ Set.univ (fun h=>log (∑i,exp (A i+h*B i))) := by
  let Z (h:ℝ) := ∑i,exp (A i+h*B i)
  have p (h:ℝ) : 0<Z h := sum_pos (fun i _=>exp_pos _) univ_nonempty
  have t (h:ℝ) : (∑i,exp (A i+h*B i-log (Z h)))=1 := by
    simp only [exp_sub,exp_log (p h),←sum_div]
    exact div_self (p h).ne'
  change ConvexOn ℝ Set.univ (fun h=>log (Z h))
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb e
  simp only [smul_eq_mul]
  apply (Real.log_le_iff_le_exp (p _)).mpr
  apply (div_le_one (exp_pos _)).mp
  have q (i:I) := convexOn_exp.2
    (Set.mem_univ (A i+x*B i-log (Z x))) (Set.mem_univ (A i+y*B i-log (Z y))) ha hb e
  change (∑i,exp (A i+(a*x+b*y)*B i)) / _ ≤ _
  rw [sum_div]
  calc
    _ ≤ ∑i,(a*exp (A i+x*B i-log (Z x))+b*exp (A i+y*B i-log (Z y))) := by
      apply sum_le_sum
      intro i _
      rw [←exp_sub,show A i+(a*x+b*y)*B i-(a*log (Z x)+b*log (Z y))=
        a*(A i+x*B i-log (Z x))+b*(A i+y*B i-log (Z y)) by
        linarith only [congrArg (fun u:ℝ=>u*A i) e]]
      exact q i
    _ = 1 := by rw [sum_add_distrib,←mul_sum,←mul_sum,t,t,mul_one,mul_one,e]

theorem physicalConvex (L:ℕ) [NeZero L] (K:ℝ) :
    ConvexOn ℝ Set.univ (fun h=>log (cubicZ L K h)) :=
  cumulantConvex (fun S:Finset (Tor L)=>K*(3*(Fintype.card (Tor L):ℝ)-2*edges L S))
    (fun S=>(Fintype.card (Tor L):ℝ)-2*S.card)

theorem convexPressure (K:ℝ) (k:0≤K) : ConvexOn ℝ Set.univ (pressure K) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb e
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto (pressureLimit K _ k)
    (((pressureLimit K x k).const_mul a).add ((pressureLimit K y k).const_mul b))
  filter_upwards with L
  have h := (physicalConvex (L+3) K).2 hx hy ha hb e
  simp only [smul_eq_mul] at h
  simp only [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms cumulantConvex
#print axioms physicalConvex
#print axioms convexPressure

end Audit228
end
end

/- Right228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

def zeroFieldRight (K:ℝ) := sInf (deriv (pressure K) '' Set.Ioi 0)

theorem derivNonneg (K h:ℝ) (hk:0≤K) (hh:0<h) : 0≤deriv (pressure K) h := by
  rw [(pressureDerivative K h hk hh).deriv,tanh_eq_sinh_div_cosh]
  exact mul_nonneg (div_nonneg (sinh_pos_iff.mpr hh).le (cosh_pos _).le)
    (tsum_nonneg (fun i=>mul_nonneg (momentIcc _ hk i).1 (pow_nonneg (waveRange _).1 _)))

theorem zeroFieldBounds (K:ℝ) (hk:0≤K) :
    0≤zeroFieldRight K ∧ ∀h:ℝ,0<h→zeroFieldRight K ≤ deriv (pressure K) h := by
  have n : (deriv (pressure K) '' Set.Ioi 0).Nonempty := ⟨_,1,(zero_lt_one : (0:ℝ)<1),rfl⟩
  have t : 0∈lowerBounds (deriv (pressure K) '' Set.Ioi 0) := by
    rintro _ ⟨h,hh,rfl⟩
    exact derivNonneg _ _ hk hh
  exact ⟨le_csInf n t,fun h hh=>csInf_le ⟨0,t⟩ ⟨h,hh,rfl⟩⟩

/-- Spontaneous magnetization is the right limit of the infinite-volume
    pressure derivative, with volume taken to infinity before field to zero. -/
theorem zeroFieldLimit (K:ℝ) (hk:0≤K) :
    Tendsto (deriv (pressure K)) (𝓝[>] 0) (𝓝 (zeroFieldRight K)) := by
  have c := (convexPressure K hk).subset (Set.subset_univ (Set.Ioi 0)) (convex_Ioi 0)
  have a := c.monotoneOn_deriv (fun h hh=>(pressureDerivative K h hk hh).differentiableAt)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hb.trans_le ((zeroFieldBounds K hk).2 h hh)
  · intro b hb
    have n : (deriv (pressure K) '' Set.Ioi 0).Nonempty := ⟨_,1,(zero_lt_one : (0:ℝ)<1),rfl⟩
    obtain ⟨_,⟨h,hh,rfl⟩,l⟩ := exists_lt_of_csInf_lt n hb
    filter_upwards [Ioo_mem_nhdsWithin_Ioi (show (0:ℝ)∈Set.Ico 0 h from ⟨le_rfl,hh⟩)]
      with x hx
    exact (a hx.1 hh hx.2.le).trans_lt l

theorem tunable (u:ℝ) (hu:u∈Set.Ioo 0 1) :
    ∃h:ℝ,0<h ∧ tanh h=u ∧ 1/cosh h^2=1-u^2 := by
  have a : 0<1+u := by linarith only [hu.1]
  have p : 0<fug u := div_pos (sub_pos.mpr hu.2) a
  have t : fug u<1 := (div_lt_one a).mpr (by linarith only [hu.1])
  let h := -(log (fug u))/2
  have hh : 0<h := div_pos (neg_pos.mpr (log_neg p t)) (by norm_num)
  have b : exp (-2*h)=fug u := by
    rw [show -2*h=log (fug u) by dsimp [h];ring,exp_log p]
  have w := (realChange h).1
  rw [abs_of_pos hh,b,fugInv u ⟨hu.1.le,hu.2.le⟩] at w
  refine ⟨h,hh,?_,w.symm⟩
  rw [tanh_eq_sinh_div_cosh]
  have e : (sinh h/cosh h)^2=u^2 := by
    have ch := cosh_pos h
    rw [eq_div_iff (by positivity)] at w
    rw [div_pow,div_eq_iff (by positivity)]
    linarith only [w,cosh_sq_sub_sinh_sq h]
  have p' : 0<sinh h/cosh h+u :=
    add_pos (div_pos (sinh_pos_iff.mpr hh) (cosh_pos h)) hu.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (sinh h/cosh h-u)*(sinh h/cosh h+u)=0 by linarith only [e])).resolve_right p'.ne')

theorem signalBound (K u:ℝ) (hk:0≤K) (hu:u∈Set.Ioo 0 1) :
    zeroFieldRight K≤u*magneticSeries (physicalMom K) (1-u^2) := by
  obtain ⟨h,a,b,c⟩ := tunable _ hu
  have t := (zeroFieldBounds K hk).2 h a
  rw [(pressureDerivative K h hk a).deriv,b,c] at t
  exact t

#print axioms derivNonneg
#print axioms zeroFieldBounds
#print axioms zeroFieldLimit
#print axioms tunable
#print axioms signalBound

end Audit228
end
end

/- Window228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

def window (K:ℝ) (N:ℕ) := ∑j∈range (N+1),physicalMom K j

theorem geomUpper (x:ℝ) (hx:x∈Set.Ico 0 1) (M:ℕ) :
    ∑j∈range M,x^j≤1/(1-x) := by
  rw [le_div_iff (sub_pos.mpr hx.2),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx.1 _)

theorem momIntegrate {I:Type} [Fintype I] (z:I→ℝ) (M:ℕ) (w:ℝ) :
    ∑ k∈range M,mom z k*w^k = (∑i,∑ k∈range M,(w*z i)^k)/(Fintype.card I:ℝ) := by
  simp only [mom,div_mul_eq_mul_div,←sum_div,sum_mul,mul_pow]
  rw [sum_comm]
  simp only [mul_comm]

theorem magCutoff (K u:ℝ) (hk:0≤K) (hu:u∈Set.Ioo 0 1)
    (N M:ℕ) (e:u^2*((N:ℝ)+1)=1) :
    ∑j∈range M,physicalMom K j*(1-u^2)^j ≤ window K N := by
  obtain ⟨a,b⟩ := tempRange _ hk
  obtain ⟨r,p,c,z,_⟩ := torSplit (2*(N+M)+3) _ a b (by omega)
  let v := fun i=>axis (r i)
  have s (k:ℕ) (h:k≤N+M) : physicalMom K k=mom v k :=
    (stableTable _ _ a b r p c k (by omega)).symm
  have t : window K N=∑j∈range (N+1),mom v j*(1:ℝ)^j := by
    apply sum_congr rfl
    intro i hi
    have d := mem_range.mp hi
    rw [one_pow,mul_one,s i (by omega)]
  have l : (∑j∈range M,physicalMom K j*(1-u^2)^j)=∑j∈range M,mom v j*(1-u^2)^j := by
    apply sum_congr rfl
    intro i hi
    have d := mem_range.mp hi
    rw [s i (by omega)]
  rw [l,t,momIntegrate,momIntegrate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  have w := wave u ⟨hu.1.le,hu.2.le⟩
  have h : (1-u^2)*v i∈Set.Ico 0 1 :=
    ⟨mul_nonneg w.1 (z i).1,(mul_le_of_le_one_left (z i).1 w.2).trans_lt (z i).2⟩
  rw [one_mul]
  exact (geomUpper _ h M).trans
    (compareWindow N (v i) u e (sub_pos.mpr h.2) ⟨(z i).1,(z i).2.le⟩)

/-- Equation (8.4) at every positive N and every ferromagnetic K. -/
theorem magnetBound (K:ℝ) (N:ℕ) (hk:0≤K) (hn:0<N) :
    zeroFieldRight K≤1/√((N:ℝ)+1)*window K N := by
  let u := 1/√((N:ℝ)+1)
  obtain ⟨a,b,e⟩ := tune N hn
  have g : u∈Set.Ioo 0 1 := ⟨a,b⟩
  have w : 1-u^2∈Set.Ico 0 1 :=
    ⟨(wave u ⟨a.le,b.le⟩).1,sub_lt_self _ (pow_pos g.1 2)⟩
  apply (signalBound _ u hk g).trans
  apply mul_le_mul_of_nonneg_left _ g.1.le
  apply le_of_tendsto (magSummable _ (momentIcc _ hk) _ w).hasSum.tendsto_sum_nat
  filter_upwards with M
  exact magCutoff _ _ hk g N M e

#print axioms momIntegrate
#print axioms magCutoff
#print axioms magnetBound

end Audit228
end
end

/- MagFloor228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem splitBound (K u:ℝ) (r:ℕ) (hk:0≤K) (hu:u∈Set.Ioo 0 1) :
    zeroFieldRight K≤r*u+physicalMom K r/u := by
  let w := 1-u^2
  let m := physicalMom K
  have hw : w∈Set.Ico 0 1 :=
    ⟨(wave u ⟨hu.1.le,hu.2.le⟩).1,sub_lt_self _ (pow_pos hu.1 2)⟩
  have b := momentIcc _ hk
  have a := (magSummable m b w hw).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat r)
  apply (signalBound K u hk hu).trans
  apply le_of_tendsto (a.const_mul u)
  filter_upwards with M
  change u*(∑k∈range (M+r),m k*w^k) ≤ _
  rw [Nat.add_comm M r,sum_range_add]
  have g : (∑i∈range r,m i*w^i)≤(r:ℝ) := by
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=range r) (f:=fun i=>m i*w^i) (g:=fun _=>(1:ℝ))
        (fun i _=>(mul_le_of_le_one_left (pow_nonneg hw.1 i) (b i).2).trans
          (pow_le_one i hw.1 hw.2.le)))
  have t : (∑i∈range M,m (r+i)*w^(r+i))≤m r*(1/(1-w)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (geomUpper _ hw M) (b r).1)
    rw [mul_sum]
    apply sum_le_sum
    exact fun i _=>mul_le_mul (momentMono _ hk (Nat.le_add_right _ _))
      (pow_le_pow_of_le_one hw.1 hw.2.le (Nat.le_add_left _ _))
      (pow_nonneg hw.1 _) (b r).1
  refine (mul_le_mul_of_nonneg_left (add_le_add g t) hu.1.le).trans_eq ?_
  have z : u≠0 := hu.1.ne'
  rw [show 1-w=u^2 by dsimp [w];ring]
  change u*((r:ℝ)+m r*(1/u^2))=r*u+m r/u
  field_simp
  ring

theorem magneticSquare (K:ℝ) (r:ℕ) (hk:0≤K) (hr:0<r) :
    zeroFieldRight K^2≤4*r*physicalMom K r := by
  let m := zeroFieldRight K
  have z := (zeroFieldBounds K hk).1
  rcases z.eq_or_lt with e|p
  · rw [←e,zero_pow (by decide : (2:ℕ)≠0)]
    exact mul_nonneg (by positivity) (momentIcc _ hk r).1
  have h : (1:ℝ)≤r := by exact_mod_cast hr
  have b : m<2 := by
    have d := magnetBound K 1 hk (by decide)
    have t := (tune 1 (by decide)).2.1
    have w : window K 1≤2 := by
      simpa [window,sum_range_succ,momentZero] using
        (show 1+physicalMom K 1≤2 by linarith only [(momentIcc K hk 1).2])
    exact d.trans_lt ((mul_le_mul_of_nonneg_left w (tune 1 (by decide)).1.le).trans_lt
      (by linarith only [t]))
  let u := m/(2*r)
  have q : u∈Set.Ioo 0 1 :=
    ⟨div_pos p (by positivity),(div_lt_one (by positivity)).mpr (by linarith only [b,h])⟩
  have a := splitBound K u r hk q
  have s : (r:ℝ)*u=m/2 := by dsimp [u];field_simp;ring
  change m≤r*u+physicalMom K r/u at a
  rw [s] at a
  have f := (le_div_iff q.1).mp (show m/2≤physicalMom K r/u by linarith only [a])
  dsimp only [u] at f
  field_simp at f
  change m^2 ≤ _
  linarith only [(div_le_iff (by positivity : 0<2*(2*(r:ℝ)))).mp f]

#print axioms splitBound
#print axioms magneticSquare

end Audit228
end
end

/- Critical228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

/-- The quantitative sharpness bound is an input, not asserted as a new axiom. -/
def sharp (Kc:ℝ) : Prop := ∀K:ℝ,Kc<K → 1-(Kc/K)^2≤zeroFieldRight K^2

def isThreshold (N:ℕ) (K:ℝ) : Prop := 0≤K ∧ window K N^4=(N:ℝ)+1

def thresholdFactor (N:ℕ) := √(1-1/√((N:ℝ)+1))

theorem factorPos (N:ℕ) (hn:0<N) : 0<thresholdFactor N :=
  sqrt_pos.mpr (sub_pos.mpr (tune _ hn).2.1)

theorem tunedMag (K:ℝ) (N:ℕ) (hk:0≤K) (hn:0<N) (e:window K N^4≤(N:ℝ)+1) :
    zeroFieldRight K^2≤1/√((N:ℝ)+1) := by
  have a := sqrt_le_sqrt e
  rw [show window K N^4=(window K N^2)^2 by ring,sqrt_sq (sq_nonneg _)] at a
  have t := pow_le_pow_left (zeroFieldBounds K hk).1 (magnetBound K N hk hn) 2
  rw [mul_pow] at t
  refine t.trans ((mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_eq ?_)
  field_simp

/-- Equation (8.5), valid up to and including the threshold. -/
theorem criticalBound (K Kc:ℝ) (N:ℕ) (hk:0≤K) (hc:0<Kc) (hn:0<N)
    (sh:sharp Kc) (e:window K N^4≤(N:ℝ)+1) : K*thresholdFactor N≤Kc := by
  rcases le_or_lt K Kc with h|h
  · exact (mul_le_of_le_one_right hk (sqrt_le_one.mpr (sub_le_self _ (tune _ hn).1.le))).trans h
  have kp := hc.trans h
  have a := (sh K h).trans (tunedMag K N hk hn e)
  have t : thresholdFactor N≤Kc/K := by
    have b := sqrt_le_sqrt (show 1-1/√((N:ℝ)+1)≤(Kc/K)^2 by linarith only [a])
    rwa [sqrt_sq (div_nonneg hc.le kp.le)] at b
  rw [mul_comm]
  exact (le_div_iff kp).mp t

theorem fieldFloor (K Kc:ℝ) (r:ℕ) (hc:0<Kc) (h:Kc<K) (hr:0<r) (sh:sharp Kc) :
    exp (-4*Kc)-exp (-4*K)≤4*r*physicalMom K r := by
  have kp := hc.trans h
  have a : 0≤Kc/K := div_nonneg hc.le kp.le
  have b : Kc/K<1 := (div_lt_one kp).mpr h
  have t := convexOn_exp.2 (Set.mem_univ (-4*K)) (Set.mem_univ 0) a
    (sub_nonneg.mpr b.le) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at t
  rw [show Kc/K*(-4*K)= -4*Kc by field_simp;ring] at t
  apply le_trans _ ((sh K h).trans (magneticSquare K r kp.le hr))
  have f := mul_le_of_le_one_left (exp_pos (-4*K)).le b.le
  nlinarith only [t,f,a,b]

#print axioms factorPos
#print axioms tunedMag
#print axioms criticalBound
#print axioms fieldFloor

end Audit228
end
end

/- ExistsRoot228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem windowPoly (K:ℝ) (N:ℕ) :
    window K N = 1 + 2*∑k∈range N,((1-exp (-4*K))/4)^(k+1)*fromZ (exp (-4*K)) (pal (k+1)) := by
  rw [window,sum_range_succ',momentZero,add_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  have e : exp (-4*K)=(exp (-2*K))^2 := by rw [sq,←exp_add]; congr 1; ring
  rw [e,physicalMom,palPhysical _ _ (Nat.succ_pos _),mul_assoc]

theorem windowZero (N:ℕ) : window 0 N=1 := by
  simp [windowPoly,zero_pow (Nat.succ_ne_zero _)]

theorem windowContinuous (N:ℕ) : Continuous (fun K=>window K N) := by
  simp_rw [windowPoly]
  have t : Continuous (fun K:ℝ=>exp (-4*K)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  apply continuous_const.add
  apply continuous_const.mul
  apply continuous_finset_sum
  intro k _
  exact (((continuous_const.sub t).div_const 4).pow _).mul ((zContinuous _).comp t)

theorem thresholdPos (N:ℕ) (hn:0<N) (K:ℝ) (h:isThreshold N K) : 0<K := by
  rcases h.1.eq_or_lt with z|a
  · have b : 0<(N:ℝ) := by exact_mod_cast hn
    have c := h.2
    rw [←z,windowZero,one_pow] at c
    linarith only [b,c]
  exact a

theorem existsThreshold (Kc:ℝ) (N:ℕ) (hc:0<Kc) (hn:0<N) (sh:sharp Kc) :
    ∃K:ℝ,isThreshold N K := by
  let b := (Kc+1)/thresholdFactor N
  have t := factorPos N hn
  have pb : 0<b := div_pos (by positivity) t
  have h : (N:ℝ)+1≤window b N^4 := by
    by_contra! g
    have q := criticalBound b Kc N pb.le hc hn sh g.le
    rw [show b*thresholdFactor N=Kc+1 from div_mul_cancel₀ _ t.ne'] at q
    linarith only [q]
  have a : window 0 N^4≤(N:ℝ)+1 := by
    rw [windowZero,one_pow]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨K,hk,e⟩ := intermediate_value_Icc pb.le
    ((windowContinuous N).pow 4).continuousOn (show (N:ℝ)+1∈Set.Icc _ _ from ⟨a,h⟩)
  exact ⟨K,hk.1,e⟩

theorem existsLeastThreshold (Kc:ℝ) (N:ℕ) (hc:0<Kc) (hn:0<N) (sh:sharp Kc) :
    ∃K:ℝ,IsLeast {K:ℝ | isThreshold N K} K := by
  have c : IsClosed {K:ℝ | isThreshold N K} :=
    (isClosed_le continuous_const continuous_id').inter
      (isClosed_eq ((windowContinuous N).pow 4) continuous_const)
  exact ⟨_,c.isLeast_csInf (existsThreshold Kc N hc hn sh) ⟨0,fun _ h=>h.1⟩⟩

#print axioms windowPoly
#print axioms windowZero
#print axioms windowContinuous
#print axioms thresholdPos
#print axioms existsThreshold
#print axioms existsLeastThreshold

end Audit228
end
end

/- Regular228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

/-- A consequence of joint analyticity below the critical coupling.
    This external input is stated in physical variables, without any root data. -/
def regularBelow (Kc:ℝ) : Prop := ∀a:ℝ,0≤a→a<Kc→∃B δ:ℝ,0<δ ∧
  ∀K∈Set.Icc (0:ℝ) a,∀h∈Set.Ioo (0:ℝ) δ,deriv (pressure K) h≤B*tanh h

def subcriticalBound (Kc:ℝ) : Prop := ∀a:ℝ,0≤a→a<Kc→∃B:ℝ,
  ∀K∈Set.Icc (0:ℝ) a,∀N:ℕ,window K N ≤ B

theorem windowBound (K B δ:ℝ) (N:ℕ) (hk:0≤K) (d:0<δ)
    (r:∀h∈Set.Ioo (0:ℝ) δ,deriv (pressure K) h≤B*tanh h) : window K N≤B := by
  let f (h:ℝ) := ∑j∈range (N+1),physicalMom K j*(1/cosh h^2)^j
  have c : Continuous f := by
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((continuous_const.div (continuous_cosh.pow 2)
      (fun h=>pow_ne_zero _ (cosh_pos h).ne')).pow i)
  have t : Tendsto f (𝓝[>] 0) (𝓝 (window K N)) := by
    rw [show window K N=f 0 by simp [window,f]]
    exact (c.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto t
  filter_upwards [Ioo_mem_nhdsWithin_Ioi (show (0:ℝ)∈Set.Ico 0 δ from ⟨le_rfl,d⟩)]
    with h hh
  have u : 0<tanh h := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr hh.1) (cosh_pos h)
  have b := r h hh
  rw [(pressureDerivative _ _ hk hh.1).deriv,mul_comm B] at b
  apply le_trans _ (le_of_mul_le_mul_left b u)
  have w := fieldRange h hh.1
  exact sum_le_tsum _ (fun i _=>mul_nonneg (momentIcc _ hk i).1 (pow_nonneg w.1.le i))
    (magSummable _ (momentIcc _ hk) _ ⟨w.1.le,w.2⟩)

theorem belowFromRegular (Kc:ℝ) (reg:regularBelow Kc) : subcriticalBound Kc := by
  intro a ap ac
  obtain ⟨B,δ,b,g⟩ := reg a ap ac
  exact ⟨B,fun K k N=>windowBound K B δ N k.1 b (g K k)⟩

#print axioms windowBound
#print axioms belowFromRegular

end Audit228
end
end

/- Threshold228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem factorLimit : Tendsto thresholdFactor atTop (𝓝 1) := by
  have h : Tendsto (fun n:ℕ=>1/√((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,
      sqrt_div (zero_le_one : (0:ℝ)≤1),sqrt_one,sqrt_zero]
      using (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).sqrt
  simpa only [sub_zero,sqrt_one] using (h.const_sub 1).sqrt

theorem thresholdLimit (Kc:ℝ) (K:ℕ→ℝ) (hc:0<Kc) (a:sharp Kc) (b:regularBelow Kc)
    (e:∀N,0<N→isThreshold N (K N)) : Tendsto K atTop (𝓝 Kc) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro d hd
    obtain ⟨B,hB⟩ := belowFromRegular Kc b (max d 0) (le_max_right _ _) (max_lt hd hc)
    have t : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [t.eventually (eventually_gt_atTop (B^4)),eventually_gt_atTop (0:ℕ)]
      with n hn pn
    by_contra! h
    have f := e n pn
    have w : 0≤window (K n) n := sum_nonneg (fun i _=>(momentIcc _ f.1 i).1)
    have z := pow_le_pow_left w (hB _ ⟨f.1,h.trans (le_max_left _ _)⟩ n) 4
    rw [f.2] at z
    change B^4<(n:ℝ) at hn
    linarith only [z,hn]
  · intro d hd
    have t := factorLimit.const_mul d
    rw [mul_one] at t
    filter_upwards [t.eventually (lt_mem_nhds hd),eventually_gt_atTop (0:ℕ)] with n hn pn
    have f := e n pn
    have z := criticalBound _ _ n f.1 hc pn a f.2.le
    exact lt_of_mul_lt_mul_right (z.trans_lt hn) (factorPos n pn).le

theorem upperTemp (K Kc:ℝ) (N:ℕ) (hc:0<Kc) (hn:0<N) (a:sharp Kc) (e:isThreshold N K) :
    1/Kc≤1/(K*thresholdFactor N) :=
  one_div_le_one_div_of_le (mul_pos (thresholdPos _ hn K e) (factorPos _ hn))
    (criticalBound K Kc N e.1 hc hn a e.2.le)

theorem upperLimit (Kc:ℝ) (K:ℕ→ℝ) (hc:0<Kc) (a:sharp Kc) (b:regularBelow Kc)
    (e:∀N,0<N→isThreshold N (K N)) :
    Tendsto (fun N=>1/(K N*thresholdFactor N)) atTop (𝓝 (1/Kc)) := by
  have t := (thresholdLimit Kc K hc a b e).mul factorLimit
  rw [mul_one] at t
  exact tendsto_const_nhds.div t hc.ne'

#print axioms factorLimit
#print axioms thresholdLimit
#print axioms upperTemp
#print axioms upperLimit

end Audit228
end
end

/- Recovery228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

def lowerEnvelope (K:ℕ→ℝ) (N:ℕ) :=
  sInf ((fun n=>1/(K n*thresholdFactor n)) '' Set.Icc 1 N)

theorem envelopeBounds (Kc:ℝ) (K:ℕ→ℝ) (N:ℕ) (hc:0<Kc) (hn:0<N) (a:sharp Kc)
    (e:∀n,0<n→isThreshold n (K n)) :
    1/Kc≤lowerEnvelope K N ∧ lowerEnvelope K N≤1/(K N*thresholdFactor N) := by
  have p : 1/Kc∈lowerBounds ((fun n=>1/(K n*thresholdFactor n)) '' Set.Icc 1 N) := by
    rintro _ ⟨i,h,rfl⟩
    exact upperTemp _ _ i hc h.1 a (e i h.1)
  have t : 1/(K N*thresholdFactor N)∈((fun n=>1/(K n*thresholdFactor n)) '' Set.Icc 1 N) :=
    ⟨N,⟨hn,le_rfl⟩,rfl⟩
  exact ⟨le_csInf ⟨_,t⟩ p,csInf_le ⟨_,p⟩ t⟩

theorem envelopeMono (Kc:ℝ) (K:ℕ→ℝ) (hc:0<Kc) (a:sharp Kc)
    (e:∀n,0<n→isThreshold n (K n)) :
    AntitoneOn (lowerEnvelope K) (Set.Ici 1) := by
  intro N hN M _ h
  unfold lowerEnvelope
  refine le_csInf ⟨_,N,⟨hN,le_rfl⟩,rfl⟩ ?_
  rintro _ ⟨i,hi,rfl⟩
  refine csInf_le ?_ ⟨i,⟨hi.1,hi.2.trans h⟩,rfl⟩
  refine ⟨1/Kc,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact upperTemp _ _ j hc hj.1 a (e j hj.1)

theorem upperEnvelopes (Kc:ℝ) (K:ℕ→ℝ) (hc:0<Kc) (a:sharp Kc) (b:regularBelow Kc)
    (e:∀n,0<n→isThreshold n (K n)) :
    Tendsto (lowerEnvelope K) atTop (𝓝 (1/Kc)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro d hd
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact hd.trans_le (envelopeBounds Kc K n hc hn a e).1
  · intro d hd
    filter_upwards [(upperLimit _ _ hc a b e).eventually (gt_mem_nhds hd),
      eventually_gt_atTop (0:ℕ)] with n g hn
    exact (envelopeBounds Kc K n hc hn a e).2.trans_lt g

/-- Conditional formalization of (8.3). The two outside theorems are displayed
    as hypotheses on the physical pressure derivative, not on the roots. -/
theorem criticalRecovery (Kc:ℝ) (hc:0<Kc) (a:sharp Kc) (b:regularBelow Kc) :
    ∃K:ℕ→ℝ,(∀n,0<n→IsLeast {x:ℝ | isThreshold n x} (K n)) ∧
      Tendsto K atTop (𝓝 Kc) ∧
      (∀n,0<n→1/Kc≤lowerEnvelope K n) ∧
      AntitoneOn (lowerEnvelope K) (Set.Ici 1) ∧
      Tendsto (lowerEnvelope K) atTop (𝓝 (1/Kc)) := by
  have t (n:ℕ) : ∃k:ℝ,0<n→IsLeast {x:ℝ | isThreshold n x} k := by
    by_cases h:0<n
    · obtain ⟨k,p⟩ := existsLeastThreshold Kc n hc h a
      exact ⟨k,fun _=>p⟩
    exact ⟨0,fun q=>(h q).elim⟩
  choose K h using t
  have e (n:ℕ) (hn:0<n) : isThreshold n (K n) := (h n hn).1
  exact ⟨K,h,thresholdLimit _ _ hc a b e,fun n hn=>(envelopeBounds Kc K n hc hn a e).1,
    envelopeMono Kc K hc a e,upperEnvelopes _ _ hc a b e⟩

#check criticalRecovery
#print axioms envelopeBounds
#print axioms envelopeMono
#print axioms upperEnvelopes
#print axioms criticalRecovery

end Audit228
end
end

#print Audit228.sharp
#print Audit228.regularBelow
#print Audit228.isThreshold
