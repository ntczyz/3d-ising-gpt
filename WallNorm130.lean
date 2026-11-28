import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace WallNorm130
open scoped BigOperators
noncomputable section
def size (d : Nat) (r : ℝ) (f : Nat → ℝ) := ∑ k ∈ Finset.range (d+1), |f k| *r^k
def conv (d : Nat) (f g : Nat → ℝ) (k : Nat) :=
  ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1), if k=i+j then f i*g j else 0

theorem convolution (d : Nat) (r : ℝ) (hr : 0≤r) (f g : Nat → ℝ) :
    size d r (conv d f g) ≤ size d r f * size d r g := by
  let S := Finset.range (d+1)
  let h := fun (k i j : Nat) => if k=i+j then |f i| *r^i*(|g j| *r^j) else 0
  have localBound (k : Nat) : |conv d f g k| *r^k ≤ ∑ i ∈ S,∑ j ∈ S,h k i j := by
    unfold conv
    apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr k))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr k))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases eqn : k=i+j
    · simp [h,eqn,abs_mul,pow_add,mul_comm,mul_assoc,mul_left_comm]
    · simp [h,eqn]
  calc
    _ ≤ ∑ k ∈ S,∑ i ∈ S,∑ j ∈ S,h k i j := Finset.sum_le_sum (fun k _ => localBound k)
    _ = ∑ i ∈ S,∑ j ∈ S,∑ k ∈ S,h k i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ S,∑ j ∈ S,|f i| *r^i*(|g j| *r^j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [h,Finset.sum_ite_eq',Finset.sum_ite_eq]
      split
      · exact le_rfl
      · positivity
    _ = _ := by simp [size,S,Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_comm

-- R=1−ER in every truncated ring; no assumption that the infinite series converges.
theorem reciprocal (n e m : ℝ) (hm : 1≤m) (_hn : 0≤n)
    (small : e*m≤m-1) (recur : n≤1+e*n) : n≤m := by
  have h : 0<1-e := by nlinarith only [small,hm,mul_nonneg (by linarith : 0≤m) (show 0≤(1:ℝ) by norm_num)]
  by_contra! bad
  nlinarith only [small,recur,mul_pos (sub_pos.mpr bad) h]

theorem defect (n e m : ℝ) (hm : 1≤m) (hn : 0≤n) (he : 0≤e)
    (small : e*m≤m-1) (recur : n≤1+e*n) : e*n≤m-1 :=
  (mul_le_mul_of_nonneg_left (reciprocal n e m hm hn small recur) he).trans small

theorem cut_bound (a b c sx sy sz k : Nat)
    (hx : b+c≤sx+1) (hy : a+c≤sy+1) (hz : a+b≤sz+1)
    (per : 2*(sx+sy+sz)≤k) : 4*(a+b+c)≤k+6 := by omega

def row (s t : Bool) := if s=t then (0:Nat) else 1
theorem perimeter_union (a b c d : Bool) :
    row (a || b) (c || d) ≤ row a c+row b d := by
  revert a b c d; decide

-- Second finite difference of the number of translations of an interval.
def fits (a l : Nat) : Int := ((a+1-l:Nat):Int)
theorem second (a l : Nat) (_hl : 0<l) :
    fits (a+2) l - 2*fits (a+1) l + fits a l = if a+2=l then 1 else 0 := by
  unfold fits
  split <;> omega
def unit (k : Nat) : ℝ := if k=0 then 1 else 0
theorem size_one (d : Nat) (r : ℝ) : size d r unit = 1 := by
  simp [size,unit,ite_mul,Finset.sum_ite_eq',apply_ite abs]

theorem size_sub (d : Nat) (r : ℝ) (hr : 0≤r) (a b : Nat → ℝ) :
    size d r (fun k => a k-b k) ≤ size d r a + size d r b := by
  unfold size
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simpa [add_mul] using mul_le_mul_of_nonneg_right (abs_sub (a k) (b k)) (pow_nonneg hr k)

def monomial (j : Nat) (k : Nat) : ℝ := if k=j then 1 else 0
theorem mono_size (d j : Nat) (r : ℝ) (hr : 0≤r) : size d r (monomial j) ≤ r^j := by
  simp only [size,monomial,apply_ite abs,abs_one,abs_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq']
  split; exact le_rfl; positivity

def product (d : Nat) : List (Nat → ℝ) → Nat → ℝ
  | [] => unit
  | f::fs => conv d f (product d fs)
theorem product_bound (d : Nat) (r M : ℝ) (hr : 0≤r) (hM : 0≤M)
    (fs : List (Nat → ℝ)) (h : ∀ f∈fs,size d r f≤M) :
    size d r (product d fs) ≤ M^fs.length := by
  induction fs with
  | nil => simp [product,size_one]
  | cons f fs ih =>
    apply (convolution d r hr _ _).trans
    rw [List.length_cons,pow_succ']
    apply mul_le_mul (h f (by simp)) (ih (fun g hg => h g (by simp [hg]))) _ hM
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr k))

theorem sum_bound {ι : Type*} (S : Finset ι) (d : Nat) (r : ℝ) (hr : 0≤r)
    (g : ι → Nat → ℝ) : size d r (fun k => ∑ i∈S,g i k) ≤ ∑ i∈S,size d r (g i) := by
  unfold size
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr k)

theorem scale_size (d : Nat) (r a : ℝ) (f : Nat → ℝ) :
    size d r (fun k => a*f k)=|a| * size d r f := by
  simp only [size,Finset.mul_sum,abs_mul,mul_assoc]

-- A complete induction step on the set of admitted wall edges.
theorem cavity {ι : Type*} (S : Finset ι) (d : Nat) (r M : ℝ)
    (hr : 0≤r) (hM : 1≤M) (sgn : ι → ℝ) (signUnit : ∀ i∈S,|sgn i|=1) (k : ι → Nat) (child : ι → List (Nat → ℝ))
    (hchild : ∀ i∈S,∀ f∈child i,size d r f≤M)
    (budget : ∑ i∈S,r^(k i)*M^((child i).length+1)≤M-1)
    (R : Nat → ℝ) :
    let E := fun j => ∑ i∈S,sgn i * conv d (monomial (k i)) (product d (child i)) j
    (∀ j≤d,R j=unit j-conv d E R j) →
    size d r R≤M ∧ size d r (conv d E R)≤M-1 := by
  intro E eqn
  have hM0 : 0≤M := by linarith
  have pos (f : Nat → ℝ) : 0≤size d r f :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
  have small : size d r E * M≤M-1 := by
    apply le_trans _ budget
    apply le_trans (mul_le_mul_of_nonneg_right (sum_bound S d r hr _) hM0)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [scale_size,signUnit i hi,one_mul,pow_succ,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hM0
    apply (convolution _ _ hr _ _).trans
    exact mul_le_mul (mono_size _ _ _ hr) (product_bound _ _ _ hr hM0 _ (hchild i hi)) (pos _) (pow_nonneg hr _)
  have matchR : size d r R=size d r (fun j => unit j-conv d E R j) :=
    Finset.sum_congr rfl (fun j hj => by rw [eqn j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))])
  have sub := size_sub d r hr unit (conv d E R)
  rw [size_one,←matchR] at sub
  have convBound := convolution d r hr E R
  have recur := sub.trans (add_le_add_left convBound 1)
  exact ⟨reciprocal _ _ _ hM (pos _) small recur,
    convBound.trans (defect _ _ _ hM (pos _) (pos _) small recur)⟩
end
end WallNorm130






