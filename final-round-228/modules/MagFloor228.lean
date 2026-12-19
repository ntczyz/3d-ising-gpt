import Window228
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
