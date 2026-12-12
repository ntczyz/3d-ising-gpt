import Words153

/-! Trace estimates in an eigenbasis.
    The principal component is outside s. v i is the ratio of the i-th
    weight to the principal one. -/
open Finset
open scoped BigOperators
noncomputable section
namespace Words153
variable {I : Type*} {s : Finset I} {v a b : I → ℝ} {u t : ℝ}

def defect (s : Finset I) (v : I → ℝ) :=
  1 - (1+∑ i ∈ s,(v i)^2) / (1+∑ i ∈ s,v i)^2

def mixture (s : Finset I) (v a b : I → ℝ) (t : ℝ) :=
  (t+∑ i ∈ s,v i*a i)/(1+∑ i ∈ s,v i*b i)

theorem purity (hv : ∀ i ∈ s, 0≤v i ∧ v i≤1) :
    let W := ∑ i ∈ s,v i
    let P := 1+∑ i ∈ s,(v i)^2
    0≤W ∧ 1≤P ∧ P≤1+W ∧ W/(1+W)≤defect s v ∧ defect s v<1 := by
  let W := ∑ i ∈ s,v i
  let P := 1+∑ i ∈ s,(v i)^2
  have wn : 0≤W := sum_nonneg (fun i h => (hv i h).1)
  have pl : 1≤P := le_add_of_nonneg_right (sum_nonneg (fun i _ => sq_nonneg (v i)))
  have ph : P ≤ 1+W := by
    apply add_le_add_left
    apply sum_le_sum
    intro i h
    rw [sq]
    exact mul_le_of_le_one_right (hv i h).1 (hv i h).2
  have pp := zero_lt_one.trans_le pl
  have wp : 0<1+W := by positivity
  refine ⟨wn,pl,ph,?_,?_⟩
  · change W/(1+W) ≤ 1-P/(1+W)^2
    rw [le_sub_comm]
    have e : 1-W/(1+W)=1/(1+W) := by field_simp
    rw [e,div_le_div_iff (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ph wp.le]
  · exact sub_lt_self _ (div_pos pp (pow_pos wp 2))

theorem spectral_interval (hv : ∀ i ∈ s, 0≤v i ∧ v i≤1) (up : 0<u)
    {S F : ℝ} (es : S=u^2*(1+∑ i ∈ s,v i)) (ef : F=u^4*(1+∑ i ∈ s,(v i)^2)) :
    0<S ∧ F/S≤u^2 ∧ u^4≤F ∧ 1-F/S^2=defect s v := by
  obtain ⟨wn,pl,ph,_⟩ := purity hv
  subst S F
  refine ⟨by positivity,(div_le_iff (by positivity)).mpr ?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ph (show 0≤u^4 by positivity)]
  · exact le_mul_of_one_le_right (by positivity) pl
  · unfold defect
    field_simp
    ring

theorem mixture_aux (hv : ∀ i ∈ s, 0≤v i ∧ v i≤1)
    (ha : ∀ i ∈ s, |a i|≤1) (hb : ∀ i ∈ s, 0≤b i ∧ b i≤1) (ht : |t|≤1) :
    let W := ∑ i ∈ s,v i
    let B := ∑ i ∈ s,v i*b i
    0≤B ∧ B≤W ∧ |mixture s v a b t - t| *(1+B) ≤ W+B := by
  let W := ∑ i ∈ s,v i
  let A := ∑ i ∈ s,v i*a i
  let B := ∑ i ∈ s,v i*b i
  have bn : 0≤B := sum_nonneg (fun i h => mul_nonneg (hv i h).1 (hb i h).1)
  have bw : B≤W := sum_le_sum (fun i h => mul_le_of_le_one_right (hv i h).1 (hb i h).2)
  have aw : |A|≤W := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro i h
    rw [abs_mul,abs_of_nonneg (hv i h).1]
    exact mul_le_of_le_one_right (hv i h).1 (ha i h)
  have bp : 0<1+B := by positivity
  have bt : |t*B|≤B := by
    rw [abs_mul,abs_of_nonneg bn]
    exact mul_le_of_le_one_left bn ht
  refine ⟨bn,bw,?_⟩
  change |(t+A)/(1+B)-t| *(1+B)≤W+B
  have e : |(t+A)/(1+B)-t| *(1+B) = |A-t*B| := by
    have h : ((t+A)/(1+B)-t)*(1+B)=A-t*B := by
      rw [sub_mul,div_mul_cancel₀ _ bp.ne']
      ring
    rw [←h,abs_mul,abs_of_pos bp]
  rw [e]
  exact (abs_sub _ _).trans (add_le_add aw bt)

theorem mixture_bound (hv : ∀ i ∈ s, 0≤v i ∧ v i≤1)
    (ha : ∀ i ∈ s, |a i|≤1) (hb : ∀ i ∈ s, 0≤b i ∧ b i≤1) (ht : |t|≤1) :
    |mixture s v a b t - t| ≤ 2 * (∑ i ∈ s,v i) ∧
    |mixture s v a b t - t| ≤ 2 * defect s v / (1-defect s v) := by
  obtain ⟨bn,bw,r⟩ := mixture_aux hv ha hb ht
  obtain ⟨_,_,_,lo,hi⟩ := purity hv
  let W := ∑ i ∈ s,v i
  have x : |mixture s v a b t - t| ≤ 2 * W := by
    apply le_trans (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right bn))
    exact r.trans (by change W+_≤2*W; linarith only [bw])
  refine ⟨x,x.trans ((le_div_iff (sub_pos.mpr hi)).mpr ?_)⟩
  have wp : 0<1+W := by dsimp [W]; linarith
  linarith only [(div_le_iff wp).mp lo]

theorem mixture_sharp (hv : ∀ i ∈ s, 0≤v i ∧ v i≤1)
    (ha : ∀ i ∈ s, |a i|≤1) (hb : ∀ i ∈ s, 0≤b i ∧ b i≤1) (ht : |t|≤1)
    (small : defect s v ≤ 1/2) :
    |mixture s v a b t - t| ≤ 2 * defect s v := by
  obtain ⟨bn,bw,r⟩ := mixture_aux hv ha hb ht
  obtain ⟨_,_,_,lo,_⟩ := purity hv
  let W := ∑ i ∈ s,v i
  let B := ∑ i ∈ s,v i*b i
  have wp : 0<1+W := by dsimp [W]; linarith
  have bp : 0<1+B := by dsimp [B]; linarith
  have we : W≤1 := by linarith only [(div_le_iff wp).mp (lo.trans small)]
  have k : (W+B)*(1+W) ≤ 2*W*(1+B) := by
    linarith only [mul_nonneg (sub_nonneg.mpr we) (show 0≤W-B from sub_nonneg.mpr bw)]
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (show (0:ℝ)≤2 by norm_num))
  rw [←mul_div_assoc,le_div_iff wp]
  apply le_of_mul_le_mul_right _ bp
  linarith only [k,mul_le_mul_of_nonneg_right r wp.le]

theorem trace_rate (x : I → ℝ) (hx : ∀ i ∈ s, 0≤x i ∧ x i<1)
    (ha : ∀ i ∈ s, |a i|≤1) (hb : ∀ i ∈ s, 0≤b i ∧ b i≤1) (ht : |t|≤1)
    {w : ℝ} (wp : 0<w) (m : ℕ) (large : 1≤g^[m] w) :
    let weights := fun i => (g^[m] (w*x i)/g^[m] w)^2
    |mixture s weights a b t - t| ≤ (8/4^m) * ∑ i ∈ s,D (x i)^2 := by
  let weights := fun i => (g^[m] (w*x i)/g^[m] w)^2
  have hv (i : I) (hi : i∈s) : 0≤weights i ∧ weights i≤1 := by
    obtain ⟨_,xn,xl,_⟩ := bound_aux wp (hx i hi).1 (hx i hi).2 m
    dsimp only [weights]
    exact ⟨sq_nonneg _, by nlinarith⟩
  apply le_trans (mixture_bound hv ha hb ht).1
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨_,xn,_⟩ := bound_aux wp (hx i hi).1 (hx i hi).2 m
  have k := suppression wp (hx i hi).1 (hx i hi).2 m large
  have eq : (4:ℝ)^m = ((2:ℝ)^m)^2 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  change 2*(_ ^ 2) ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left xn k 2) (by norm_num : (0:ℝ)≤2))
  rw [div_pow,eq]
  exact le_of_eq (by ring)

#print axioms trace_rate
#print axioms purity
#print axioms spectral_interval
#print axioms mixture_bound
#print axioms mixture_sharp
end Words153

