import Kernel202
namespace AllOrders216
open Finset
noncomputable section
variable {V I : Type*}

def up (x : ℝ) := (1-x^3)/(1+x^3)
def minFault (x : ℝ) := x^3/(1+x^3)

theorem up_bounds (x : ℝ) (p : 0≤x) (q : x≤1) :
    0≤up x ∧ up x≤1 ∧ up x*(1+x^3)≤1 ∧ 1-up x=2*minFault x := by
  have h : 0<1+x^3 := by positivity
  have b := pow_nonneg p 3
  have a := pow_le_one 3 p q
  unfold up minFault
  rw [div_mul_cancel₀ _ h.ne']
  exact ⟨div_nonneg (by linarith) h.le,(div_le_one h).mpr (by linarith),
    by linarith,by field_simp;ring⟩

theorem minFault_bound (x : ℝ) (p : 0≤x) (q : x≤1) :
    0 ≤ minFault x ∧ minFault x ≤ x^3 ∧ x^3/2 ≤ minFault x ∧
    |minFault x-x^3|≤x^6 := by
  have d : 0<1+x^3 := by positivity
  have e := pow_nonneg p 3
  have b : minFault x ≤ x^3 := div_le_self e (by linarith)
  have a := pow_le_one 3 p q
  refine ⟨by unfold minFault; positivity,b,?_,?_⟩
  · exact div_le_div_of_nonneg_left e d (by linarith)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr b)]
    calc
      _ = x^6/(1+x^3) := by unfold minFault; field_simp;ring
      _ ≤ _ := div_le_self (by positivity) (by linarith)

theorem checkerSize (a b k r : ℕ) (h : k≤a+b+r) : (k-r)/2 ≤ max a b := by omega

theorem damp (t : ℝ) (F : Finset V) (f : V → ℝ) (h : ∀ i∈F,|f i| ≤ t) :
    |∏ i∈F,f i|≤t^F.card := by
  rw [abs_prod,← prod_const]
  exact prod_le_prod (fun i _ => abs_nonneg _) h

theorem local_damp (E : Finset I) (w Y X : I → ℝ) (C : Finset V) (m : I→ V→ℝ)
    (t : ℝ) (n : ℕ) (h : 0 ≤ t) (u : t≤1)
    (hw : ∀ i∈E,0≤w i) (x : ∀ i∈E,|X i|≤1) (b : ∀ i∈E,∀ v∈C, |m i v|≤t)
    (c : n≤C.card) :
    |∑ i∈E,w i*Y i*X i*(∏ v∈C,m i v)|≤(∑i∈E,w i*|Y i|)*t^n := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have p := hw i hi
  have g := (damp _ _ _ (b i hi)).trans (pow_le_pow_of_le_one h u c)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg p]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (x i hi)) g
    (abs_nonneg _) (by positivity)

theorem product_replace (t : ℝ) (k r : ℕ) (G : ℕ→ℝ) (z : G 0=1)
    (p : 0≤t) (u : t≤1) (B : ℝ) (b : 0≤B)
    (c : ∀ i<k, |G (i+1)-t*G i| ≤ B*t^((i+1-r)/2)) :
    |G k - t^k| ≤ k*B*t^((k-r)/2) := by
  induction k with
  | zero => simp [z]
  | succ k ih =>
    have a := mul_le_mul_of_nonneg_left (ih (fun i hi => c i (by omega))) p
    have e := pow_le_pow_of_le_one p u
      (show (k+1-r)/2 ≤ (k-r)/2+1 by omega)
    have s := mul_le_mul_of_nonneg_left e
      (show 0 ≤ (k:ℝ)*B by positivity)
    rw [pow_succ t ((k-r)/2)] at s
    rw [pow_succ' t k,show G (k+1)-t*t^k=(G (k+1)-t*G k)+t*(G k-t^k) by ring]
    apply le_trans (abs_add _ _)
    rw [abs_mul,abs_of_nonneg p,Nat.cast_succ]
    linarith only [c k (by omega),a,s]

#print axioms up_bounds
#print axioms minFault_bound
#print axioms checkerSize
#print axioms damp
#print axioms local_damp
#print axioms product_replace
end
end AllOrders216
