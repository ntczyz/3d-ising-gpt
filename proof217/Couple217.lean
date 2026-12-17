import Kernel202
set_option autoImplicit false
namespace Squeeze217
open Finset
noncomputable section
variable {I V : Type*}

theorem scaledProduct (A : Finset V) (f g d : V→ℝ) (w : ℝ) (h : 0≤w)
    (q : ∀i∈A,|f i|≤1∧|g i|≤1∧w*|g i-f i|≤d i) :
    w*|(∏i∈A,g i)-(∏i∈A,f i)|≤∑i∈A,d i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    obtain ⟨_,u,r⟩ := q i (mem_insert_self _ _)
    have p := fun j (hj : j∈A) => q j (mem_insert_of_mem hj)
    specialize ih p
    have x : |∏j∈A,f j|≤1 := by
      rw [abs_prod]
      exact prod_le_one (fun j _ => abs_nonneg _) (fun j hj => (p j hj).1)
    rw [prod_insert hi,prod_insert hi,sum_insert hi,
      show g i*(∏j∈A,g j)-f i*(∏j∈A,f j) =
        (g i-f i)*(∏j∈A,f j)+g i*((∏j∈A,g j)-(∏j∈A,f j)) by ring]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add _ _) h)
    rw [mul_add,abs_mul,abs_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) x) h).trans r)
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) u) h).trans ih)

theorem productLip (A : Finset V) (x y : V→ℝ)
    (d : ∀i∈A, |x i|≤1 ∧ |y i|≤1 ∧ x i≤y i) :
    |(∏i∈A,y i)-(∏i∈A,x i)|≤∑i∈A,(y i-x i) := by
  rw [←one_mul (abs _)]
  apply scaledProduct _ _ _ _ 1 zero_le_one
  intro i hi
  obtain ⟨a,b,c⟩ := d i hi
  exact ⟨a,b,by rw [one_mul,abs_of_nonneg (sub_nonneg.mpr c)]⟩

theorem cylinderLip (A : Finset V) (x y : V→ℝ) (η : V→ℝ)
    (d : ∀i∈A, |x i|≤1 ∧ |y i|≤1 ∧ x i≤y i) (s : ∀i∈A, |η i|=1) :
    2*|(∏i∈A,(1+η i*y i)/2)-(∏i∈A,(1+η i*x i)/2)|≤∑i∈A,(y i-x i) := by
  apply scaledProduct _ _ _ _ 2 (by norm_num)
  intro i hi
  obtain ⟨a,b,c⟩ := d i hi
  have half (z : ℝ) (h : |z|≤1) : |(1+η i*z)/2|≤1 := by
    have e := abs_add 1 (η i*z)
    rw [abs_one,abs_mul,s i hi,one_mul] at e
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  refine ⟨half _ a,half _ b,?_⟩
  rw [show (1+η i*y i)/2-(1+η i*x i)/2=η i*(y i-x i)/2 by ring,
    abs_div,abs_mul,s i hi,abs_of_nonneg (sub_nonneg.mpr c),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

theorem finiteCouple (E : Finset I) (A : Finset V) (p f g : I→ℝ) (a b : I→V→ℝ)
    (w e : ℝ) (h : ∀i∈E,0≤p i)
    (q : ∀i∈E,w*|g i-f i|≤∑v∈A,(b i v-a i v))
    (r : ∀v∈A,(∑i∈E,p i*(b i v-a i v))≤e) (t : 0≤w) :
    w*|(∑i∈E,p i*g i)-(∑i∈E,p i*f i)|≤A.card*e := by
  rw [←sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) t)
  rw [mul_sum]
  calc
    _ ≤ ∑ i∈E, ∑ v∈A,p i*(b i v-a i v) := by
      apply sum_le_sum
      intro i hi
      rw [←mul_sub,abs_mul,abs_of_nonneg (h i hi),mul_left_comm,←mul_sum]
      exact mul_le_mul_of_nonneg_left (q _ hi) (h _ hi)
    _ ≤ _ := by
      rw [sum_comm,←nsmul_eq_mul,←sum_const]
      exact sum_le_sum r

theorem noClip (k : ℕ) (g h c B δ : ℝ) (p : (k:ℝ)*|g-c|≤B)
    (q : (k:ℝ)*|h-c|≤B) (r : |h-g|≤k*δ) (d : 0≤δ) : |h-g|^2≤2*B*δ := by
  have a := mul_le_mul_of_nonneg_left (abs_sub_le h c g) (Nat.cast_nonneg (α:=ℝ) k)
  rw [abs_sub_comm c g] at a
  have b : (k:ℝ)*|h-g| ≤ 2*B := by linarith
  linarith only [mul_le_mul_of_nonneg_right r (abs_nonneg (h-g)),
    mul_le_mul_of_nonneg_right b d]

theorem sameBlock (k : ℕ) (g h B δ : ℝ) (l : 0≤g) (u : 0≤h) (p : (k:ℝ)*g≤B)
    (q : (k:ℝ)*h≤B) (r : 2*|h-g|≤k*δ) (d : 0≤δ) : 2*|h-g|^2≤B*δ := by
  have b : (k:ℝ)*|h-g| ≤ B := by
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),←abs_mul,abs_le]
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) l,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) u]
  linarith only [mul_le_mul_of_nonneg_right r (abs_nonneg (h-g)),
    mul_le_mul_of_nonneg_right b d]

#print axioms scaledProduct
#print axioms productLip
#print axioms cylinderLip
#print axioms finiteCouple
#print axioms noClip
#print axioms sameBlock
end
end Squeeze217
