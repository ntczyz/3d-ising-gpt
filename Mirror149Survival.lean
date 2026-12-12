import Mirror149Kernel
open scoped BigOperators Matrix
namespace Mirror149
open Finset Tile148 Diagonal148 Pauli149
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem h_total (q : ℝ) (E : Finset (I × I)) (x : Label I) :
    (∑ y, hKernel q E x y) = q ^ (equalEdges E x.2).card := by
  have h : hflip q + hstay q = q := by unfold hflip hstay; ring
  have b := prod_add (fun _ => hflip q) (fun _ => hstay q) (equalEdges E x.2)
  simp only [prod_const,h] at b
  simp only [hKernel,Matrix.of_apply]
  rw [sum_comm]
  simpa [hwt] using b.symm

theorem v_total (t : ℝ) (x : Label I) :
    (∑ y, vKernel t x y) = t ^ x.1.card := by
  have h : vflip t + vstay t = 1 := by unfold vflip vstay; ring
  have b := prod_add (fun _ => vflip t) (fun _ => vstay t) (free x.1)
  simp only [prod_const,h,one_pow] at b
  simp only [vKernel,Matrix.of_apply]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,vwt,mul_assoc,← mul_sum,←b,mul_one]

theorem killH_total (q : ℝ) (hq : 1 ≤ q) (E : Finset (I × I)) (x : Label I) :
    (∑ y, killH q E x y) = (q⁻¹)^(cut x.2 E).card := by
  have sub : equalEdges E x.2 ⊆ E := filter_subset _ _
  have dif : cut x.2 E = E \ equalEdges E x.2 := by
    ext e
    simp [cut,equalEdges]
    tauto
  have h : (equalEdges E x.2).card + (cut x.2 E).card = E.card := by
    rw [dif,card_sdiff sub,Nat.add_sub_of_le (card_le_card sub)]
  simp only [killH,Matrix.smul_apply,smul_eq_mul,← mul_sum,h_total]
  have ne := one_le_pow_of_one_le hq (equalEdges E x.2).card
  rw [←h,pow_add,mul_inv,mul_right_comm, inv_mul_cancel (by linarith : q^(equalEdges E x.2).card≠0),
    one_mul,inv_pow]

def SubMarkov (K : Kernel I) :=
    (∀ x y, 0 ≤ K x y) ∧ ∀ x, (∑ y, K x y) ≤ 1

theorem h_sub (q : ℝ) (hq : 1≤q) (E : Finset (I × I)) :
    SubMarkov (killH q E) := by
  have hp := zero_lt_one.trans_le hq
  have qi : q⁻¹ ≤ 1 := by rw [←one_div, div_le_iff hp,one_mul]; exact hq
  have h₁ : 0 ≤ hflip q := by
    exact div_nonneg (sub_nonneg.mpr (qi.trans hq)) (by norm_num)
  have h₂ : 0 ≤ hstay q := by unfold hstay; positivity
  constructor
  · intro x y
    rw [killH,Matrix.smul_apply,smul_eq_mul,hKernel,Matrix.of_apply]
    refine mul_nonneg (by positivity) (sum_nonneg ?_)
    intro A _
    split
    · unfold hwt
      positivity
    · exact le_rfl
  · intro x
    rw [killH_total q hq]
    exact pow_le_one _ (by positivity) qi

theorem v_sub (t : ℝ) (ht : 0≤t) (lt : t≤1) :
    SubMarkov (vKernel (I:=I) t) := by
  have h₁ : 0 ≤ vflip t := by unfold vflip; nlinarith
  have h₂ : 0 ≤ vstay t := by unfold vstay; positivity
  constructor
  · intro x y
    rw [vKernel,Matrix.of_apply]
    apply sum_nonneg
    intro B _
    split
    · unfold vwt
      positivity
    · exact le_rfl
  · intro x
    rw [v_total]
    exact pow_le_one _ ht lt

theorem sub_mul {A B : Kernel I} (ha : SubMarkov A) (hb : SubMarkov B) :
    SubMarkov (A*B) := by
  constructor
  · intro x y
    rw [Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_nonneg (ha.1 x j) (hb.1 j y)
  · intro x
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) (ha.2 x)
    intro i _
    rw [←mul_sum]
    exact mul_le_of_le_one_right (ha.1 x i) (hb.2 i)

theorem process (t q : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q) (E : Finset (I × I)) :
    SubMarkov (P t q E) :=
  sub_mul (sub_mul (h_sub q hq E) (v_sub _ ht lt)) (h_sub q hq E)

theorem all_steps {K : Kernel I} (h : SubMarkov K) (n : ℕ) : SubMarkov (K^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro x y
      rw [Matrix.one_apply]
      split <;> norm_num
    · intro x; simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    exact sub_mul ih h

def survive (K : Kernel I) (n : ℕ) (x : Label I) := ∑ y, (K^n) x y

theorem survival_step (K : Kernel I) (n : ℕ) (x : Label I) :
    survive K (n+1) x = ∑ y, K x y * survive K n y := by
  simp only [survive,pow_succ',Matrix.mul_apply,mul_sum]
  rw [sum_comm]

theorem survival_decrease {K : Kernel I} (h : SubMarkov K) (n : ℕ) (x : Label I) :
    survive K (n+1) x ≤ survive K n x := by
  have hp := all_steps h n
  simp only [survive,pow_succ,Matrix.mul_apply]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [←mul_sum]
  exact mul_le_of_le_one_right (hp.1 x i) (h.2 i)

theorem survival_bounds {K : Kernel I} (h : SubMarkov K) (n : ℕ) (x : Label I) :
    0 ≤ survive K n x ∧ survive K n x ≤ 1 :=
  ⟨sum_nonneg (fun i _ => (all_steps h n).1 x i), (all_steps h n).2 x⟩

theorem all_plus (x : Label I) : act plus (fun _ => 1) (Z x) = 1 := by
  simp [act,Z,word,chi,color,plus,spin]

theorem read_survival (t q : ℝ) (hq : 1≤q) (E : Finset (I × I)) (n : ℕ) (x : Label I) :
    act plus (fun _ => 1) (normT t q E ^ n * Z x * normT t q E ^ n) =
      survive (P t q E) n x := by
  rw [paths _ _ (zero_lt_one.trans_le hq),act_sum]
  simp only [act_smul,all_plus,mul_one,survive]

#print axioms h_total
#print axioms v_total
#print axioms killH_total
#print axioms process
#print axioms all_steps
#print axioms survival_bounds
#print axioms survival_decrease
#print axioms read_survival
end
end Mirror149
