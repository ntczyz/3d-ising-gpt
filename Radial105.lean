import MassTail105
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace Radial105
open Filter BigOperators
noncomputable section

def ray (t : ℝ) := 1-Real.exp (-t)
def value (a : ℕ → ℝ) (x : ℝ) := ∑' n,a n*x^n

theorem ray_range {t : ℝ} (ht : 0<t) : 0<ray t ∧ ray t<1 := by
  unfold ray
  constructor
  · have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    linarith
  · linarith [Real.exp_pos (-t)]

theorem harmonic (t : ℝ) (ht : 0<t) :
    HasSum (fun n : ℕ => (ray t)^(n+1)/((n:ℝ)+1)) t := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (ray_range ht).1]; exact (ray_range ht).2)
  simpa [ray] using h

theorem bounds (a : ℕ → ℝ) (non : ∀ n,0≤a n) (A : ℝ) (hA : 0<A)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop (nhds A)) :
    ∃ C E : ℝ,0≤C ∧ 0≤E ∧ ∀ t:ℝ,0<t →
      A/2*t-E ≤ value a (ray t) ∧ value a (ray t) ≤ a 0+C*t := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp ((amp.eventually (lt_mem_nhds (show A/2<A by linarith))).and
    (amp.eventually (gt_mem_nhds (show A<2*A by linarith))))
  let cap := ∑ i∈Finset.range M,(i:ℝ)*a i
  let C := 2*A+cap
  have cap0 : 0≤cap := Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (non i))
  have C0 : 0≤C := by dsimp [C]; linarith
  have upper (i : ℕ) : (i:ℝ)*a i≤C := by
    by_cases hi : i<M
    · have z := Finset.single_le_sum (s:=Finset.range M) (f:=fun j : ℕ => (j:ℝ)*a j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (non j)) (Finset.mem_range.mpr hi)
      exact z.trans (by dsimp [C,cap]; linarith)
    · exact (hm i (Nat.le_of_not_gt hi)).2.le.trans (by dsimp [C]; linarith)
  let err := fun i => if i∈Finset.range M then A/2 else 0
  have he : HasSum err (∑ i∈Finset.range M,err i) := hasSum_sum_of_ne_finset_zero (fun n h => by simp only [err,if_neg h])
  refine ⟨C,∑ i∈Finset.range M,err i,C0,Finset.sum_nonneg (fun i hi => by simp only [err,if_pos hi]; linarith),?_⟩
  intro t ht
  let z := ray t
  let h := fun n : ℕ => z^(n+1)/((n:ℝ)+1)
  let g := fun n : ℕ => a (n+1)*z^(n+1)
  have hs : HasSum h t := harmonic t ht
  have z0 : 0≤z := (ray_range ht).1.le
  have small (n : ℕ) : 0≤z^(n+1) ∧ z^(n+1)≤1 := ⟨pow_nonneg z0 _,pow_le_one _ z0 (ray_range ht).2.le⟩
  have ub (n : ℕ) : g n≤C*h n := by
    have eq : C*h n = (C/((n:ℝ)+1))*z^(n+1) := by dsimp [h]; ring
    rw [eq]
    apply mul_le_mul_of_nonneg_right _ (small n).1
    apply (le_div_iff (show (0:ℝ)<n+1 by positivity)).mpr
    simpa only [Nat.cast_succ,mul_comm] using upper (n+1)
  have gs := Summable.of_nonneg_of_le (fun i => mul_nonneg (non _) (small i).1) ub (hs.mul_left C).summable
  have lb (n : ℕ) : (A/2)*h n≤g n +err n := by
    by_cases hn : n∈Finset.range M
    · have hh : h n≤1 := (div_le_one (by positivity)).2 (by linarith [show (0:ℝ)≤n by positivity,(small n).2])
      have gg : 0≤g n := mul_nonneg (non _) (small n).1
      simpa only [err,if_pos hn] using (show (A/2)*h n ≤ g n + A/2 by nlinarith)
    · have l := (hm (n+1) (by simp at hn; omega)).1.le
      have q : (A/2)/((n:ℝ)+1)≤a (n+1) := (div_le_iff (by positivity)).2 (by simpa only [Nat.cast_succ,mul_comm] using l)
      simp only [err,if_neg hn,add_zero]
      calc
        _ = (A/2/((n:ℝ)+1))*z^(n+1) := by dsimp [h]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right q (small n).1
  have tot : value a z = a 0+∑' n,g n := by
    have big : Summable (fun n : ℕ => a n*z^n) := (summable_nat_add_iff 1).mp gs
    rw [value,←sum_add_tsum_nat_add 1 big]
    simp [g]
  have bot := tsum_le_tsum lb (hs.mul_left (A/2)).summable (gs.add he.summable)
  have top := tsum_le_tsum ub gs (hs.mul_left C).summable
  rw [(hs.mul_left _).tsum_eq,(gs.hasSum.add he).tsum_eq] at bot
  rw [(hs.mul_left _).tsum_eq] at top
  rw [tot]
  constructor <;> linarith [non 0]

theorem growth (a : ℕ → ℝ) (non : ∀ n,0≤a n) (A : ℝ) (hA : 0<A)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop (nhds A)) :
    let y := fun t => value a (ray t)
    Tendsto y atTop atTop ∧ ∀ k : ℕ,Tendsto (fun t => Real.exp (-t)*(y t)^k) atTop (nhds 0) := by
  obtain ⟨C,E,_,_,h⟩ := bounds a non A hA amp
  let y := fun t => value a (ray t)
  have large : Tendsto y atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_gt_atTop (max 0 ((B+E)/(A/2)))] with t ht
    have low := (h t ((le_max_left _ _).trans_lt ht)).1
    have hi := (div_lt_iff (show 0<A/2 by linarith)).1 ((le_max_right _ _).trans_lt ht)
    dsimp [y]; linarith
  refine ⟨large,fun k => ?_⟩
  have ex := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul ((a 0+C)^k)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) (by simpa only [mul_zero] using ex)
  · filter_upwards [large.eventually (eventually_ge_atTop (0:ℝ))] with t ht
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg ht _)
  · filter_upwards [eventually_ge_atTop (1:ℝ),large.eventually (eventually_ge_atTop (0:ℝ))] with t ht ht'
    have b := (h t (by linarith)).2
    have v : y t≤(a 0+C)*t := by dsimp [y]; nlinarith only [b,mul_nonneg (non 0) (sub_nonneg.mpr ht)]
    have u := mul_le_mul_of_nonneg_right (pow_le_pow_left ht' v k) (Real.exp_pos (-t)).le
    rw [mul_pow] at u
    change Real.exp (-t)*(y t)^k≤_
    linarith only [u]

end
end Radial105




