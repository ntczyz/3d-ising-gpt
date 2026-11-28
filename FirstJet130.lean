import CubicBranch130

namespace FirstJet130
open scoped BigOperators
open JetDisk130 LexThermo130 CubicBranch130 LimitWall130 RectMono130 Filter
noncomputable section

def lowerRow (k : Nat) : ℝ := (if k=6 then 4 else 0)+(if k=12 then -12 else 0)
theorem lower_sum (x : ℝ) : (∑' k : Nat,lowerRow k*x^k)=4*x^6-12*x^12 := by
  have eqn (k : Nat) : lowerRow k*x^k =
      (if k=6 then 4*x^6 else 0)+(if k=12 then -12*x^12 else 0) := by
    by_cases a : k=6 <;> by_cases b : k=12 <;> simp [lowerRow,a,b]
  simp_rw [eqn]
  rw [tsum_eq_sum (s:=({6,12}:Finset Nat))]
  · simp [sub_eq_add_neg]
  · intro i hi
    have a : i≠6 := fun e => hi (by simp [e])
    have b : i≠12 := fun e => hi (by simp [e])
    simp [a,b]

theorem lower_budget : Budget lowerRow radius 16 := by
  intro n
  have cmp (j : Nat) : ‖lowerRow j‖*radius^j≤
      (if j=6 then 4 else 0)+(if j=12 then 12 else 0) := by
    have hr := pow_le_one j (show 0≤radius by norm_num) (show radius≤1 by norm_num)
    by_cases a : j=6 <;> by_cases b : j=12 <;> simp_all [lowerRow,Real.norm_eq_abs]
  apply le_trans (Finset.sum_le_sum (fun j _ => cmp j))
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq]
  split <;> split <;> norm_num

theorem rational_lower (x : ℝ) (hx : 0≤x) (h1 : x≤1) :
    4*x^6-12*x^12 ≤ 4*x^6/(1+2*x^6+x^10) := by
  have hpow : x^10≤x^6 := pow_le_pow_of_le_one hx h1 (by omega)
  have den : 0<1+2*x^6+x^10 := by positivity
  apply (le_div_iff den).2
  have e : x^12=x^6*x^6 := by ring
  rw [e]
  nlinarith only [mul_nonneg (sq_nonneg (x^6)) (pow_nonneg hx 10),
    mul_nonneg (sq_nonneg (x^6)) (pow_nonneg hx 6),
    mul_nonneg (pow_nonneg hx 6) (sub_nonneg.mpr hpow)]

theorem upper_values (x : ℝ) (hx : 0<x) (hs : x<radius) :
    (∑' k : Nat,(coeff k:ℝ)*x^k)≤∑' k : Nat,(row (boxes 1) k:ℝ)*x^k := by
  rw [real_box _ ((abs_of_pos hx).trans_le hs.le)]
  have v := real_branch x hx hs
  have le : centerCorr 1 x≤centerLimit x :=
    le_ciSup (f:=fun n => centerCorr n x)
      ⟨1,fun _ ⟨n,e⟩ => e ▸ (center_bounds hx (hs.le.trans (by norm_num)) n).2⟩ 1
  change _ ≤ 1-centerCorr 1 x
  change centerLimit x=_ at v
  linarith only [le,v]

theorem matched (finite : ∀ k≤6,row (boxes 1) k=if k=6 then 4 else 0)
    (lower : ∀ x : ℝ,0<x → x<radius → 4*x^6/(1+2*x^6+x^10)≤1-infiniteCorr x)
    (k : Nat) (hk : k≤6) : coeff k=if k=6 then 4 else 0 := by
  let A := fun k => (coeff k:ℝ)
  let B := fun k => (row (boxes 1) k:ℝ)
  have lift (f : Nat → ℝ) (h : Budget f radius (2/25)) : Budget f radius 16 :=
    fun n => (h n).trans (by norm_num)
  have hA : Budget A radius 16 := lift _ (budget_limit
    (LexStable130.stable_map stable (Int.cast (R:=ℝ))) (fun l => budget (boxes l)))
  have hB : Budget B radius 16 := lift _ (budget (boxes 1))
  have low (x : ℝ) (hx : 0<x) (hs : x<radius) :
      (∑' j : Nat,lowerRow j*x^j)≤∑' j : Nat,A j*x^j := by
    rw [lower_sum]
    have le := (rational_lower x hx.le (hs.le.trans (by norm_num))).trans (lower x hx hs)
    rw [real_branch x hx hs,sub_sub_cancel] at le
    exact le
  have agrees (i : Nat) (hi : i≤6) : lowerRow i=B i := by
    have h := finite i hi
    change lowerRow i=(row (boxes 1) i:ℝ)
    rw [h]
    by_cases z : i=6 <;> simp [lowerRow,z,show i≠12 by omega]
  have sandwich (j : Nat) (hj : j≤6) : A j=B j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have ab := LexOrder130.ordered (by norm_num : 0<radius) (by norm_num) A B hA hB upper_values j
        (fun i hi => ih i hi (by omega))
      have ba := LexOrder130.ordered (by norm_num : 0<radius) (by norm_num) lowerRow A lower_budget hA low j
        (fun i hi => (agrees i (by omega)).trans (ih i hi (by omega)).symm)
      rw [agrees j hj] at ba
      exact le_antisymm ab ba
  have e : (coeff k:ℝ)=(row (boxes 1) k:ℝ) := sandwich k hk
  exact (Int.cast_injective e).trans (finite k hk)
end
end FirstJet130
