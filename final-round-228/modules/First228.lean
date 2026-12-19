import Vanish228
import Infinite228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem independentRoots (L:ℕ) [NeZero L] (t:ℂ) :
    (torPoly L 1).eval t=(t+1)^Fintype.card (Tor L) := by
  have a : Circle192.Z (tailV L) (headV L) (fun _=>1) univ (fun _=>t)=
      Circle192.Z (tailV L) (headV L) (fun _=>1) ∅ (fun _=>t) := by
    simp [Circle192.Z,Circle192.wt,Circle192.wire]
  rw [torPoly,polyEval,Yang192.poly,a,Circle192.empty,prod_const,card_univ]

theorem noFieldUnit (L:ℕ) [NeZero L] (r:Tor L→ℂ) (p:torPoly L 1=∏i,(X-C (r i))) :
    ∀i,axis (r i)=0 := by
  intro i
  have h := rootOccurs r _ p i
  rw [independentRoots] at h
  have t := eq_neg_of_add_eq_zero_left (pow_eq_zero h)
  rw [t]
  simp [axis]

theorem freePower (n:ℕ) (h:0<n) : table 1 n=0 := by
  obtain ⟨r,e,u,_,_⟩ := torSplit (2*n+3) 1 zero_le_one le_rfl (by omega)
  rw [←stableTable _ 1 zero_le_one le_rfl r e u n (by omega)]
  simp only [mom,noFieldUnit _ _ e,zero_pow h.ne',sum_const_zero,zero_div]

theorem numeratorVanish : fromZ 1 (numerator 1)=0 := by
  have h := numeratorExact 1 1 (by decide)
  rw [one_pow,freePower _ (by decide)] at h
  linarith only [h]

theorem momentAverage {I:Type} [Fintype I] [Nonempty I] (z:I→ℝ)
    (p:∀i,0≤z i) (n:ℕ) : mom z n≤((Fintype.card I:ℝ)*mom z 1)^n := by
  have h : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold mom
  rw [div_le_iff h,←mul_div_assoc,mul_div_cancel_left₀ _ h.ne']
  simp only [pow_one]
  have j := sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset I))=>
    pow_le_pow_left (p i) (single_le_sum (f:=z) (fun v _=>p v) (mem_univ i)) n)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at j
  exact j

theorem valueBound (n:ℕ) (h:0<n) (q:ℝ) (u:0≤q) (v:q≤1) :
    |fromZ (q^2) (numerator n)|≤
      (2*(Fintype.card (Tor (2*n+3)):ℝ)*fromZ (q^2) (numerator 1))^n := by
  obtain ⟨r,e,s,b,_⟩ := torSplit (2*n+3) q u v (by omega)
  have a := momentAverage (fun i=>axis (r i)) (fun i=>(b i).1) n
  rw [stableTable _ q u v r e s n (by omega),stableTable _ q u v r e s 1 (by omega)] at a
  have w := mul_le_mul_of_nonneg_left a (show (0:ℝ)≤4^n by positivity)
  have j := numeratorExact q 1 (by decide)
  rw [pow_one] at j
  rw [←numeratorExact q n h,←mul_pow,
    show (4:ℝ)*(↑(Fintype.card (Tor (2*n+3)))*table q 1)=
      2*(Fintype.card (Tor (2*n+3)):ℝ)*fromZ (q^2) (numerator 1) by
        linarith only [congrArg (fun x:ℝ=>x*(Fintype.card (Tor (2*n+3)):ℝ)) j]] at w
  have k := mul_nonneg (show (0:ℝ)≤4^n by positivity) ((boundedTable _ u v) n h).1
  rw [←numeratorExact q n h] at k
  rw [abs_of_nonneg (by linarith only [k])]
  linarith only [w,k]

#print axioms noFieldUnit
#print axioms numeratorVanish
#print axioms momentAverage
#print axioms valueBound

end Audit228
end
