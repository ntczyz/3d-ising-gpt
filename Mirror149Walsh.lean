import Mirror149Survival
import Pauli149Moment
open scoped BigOperators Matrix
namespace Mirror149
open Finset Tile148 Diagonal148 Pauli149
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

-- Finitely generated cone of Walsh characters with nonnegative coefficients.
inductive Walsh (I : Type*) : (Config I → ℝ) → Prop
  | char (S : Finset I) : Walsh I (chi S)
  | plus {f g} (a : Walsh I f) (b : Walsh I g) : Walsh I (fun x => f x + g x)
  | scale {f} {r : ℝ} (hr : 0≤r) (a : Walsh I f) : Walsh I (fun x => r*f x)

theorem at_plus {f : Config I → ℝ} (h : Walsh I f) : 0 ≤ f plus := by
  induction h with
  | char S => simp [chi,color,plus,spin]
  | plus _ _ p q => exact add_nonneg p q
  | scale hr _ p => exact mul_nonneg hr p

theorem constant : Walsh I (fun _ => 1) := by
  simpa only [chi,color,prod_empty] using Walsh.char (I:=I) ∅

theorem edge_times (e : I × I) {f : Config I → ℝ} (h : Walsh I f) :
    Walsh I (fun x => pair x e * f x) := by
  induction h with
  | char S => simpa only [chi_list,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one] using
      (show Walsh I (fun x => chi (fire S [e]) x) from Walsh.char _)
  | plus _ _ p q => simpa only [mul_add] using Walsh.plus p q
  | @scale f r hr _ p =>
    have h := Walsh.scale hr p
    simpa only [mul_left_comm r] using h

theorem pos_h (q : ℝ) (hq : 1≤q) : 0 ≤ hflip q ∧ 0 ≤ hstay q := by
  have hp := zero_lt_one.trans_le hq
  have qi : q⁻¹ ≤ 1 := by rw [←one_div,div_le_iff hp,one_mul]; exact hq
  exact ⟨div_nonneg (sub_nonneg.mpr (qi.trans hq)) (by norm_num),
    div_nonneg (add_nonneg hp.le (inv_nonneg.mpr hp.le)) (by norm_num)⟩

theorem boltz_times (q : ℝ) (hq : 1≤q) (E : Finset (I × I))
    {f : Config I → ℝ} (h : Walsh I f) :
    Walsh I (fun x => boltzmann q E x * f x) := by
  induction E using Finset.induction_on with
  | empty => simpa [boltzmann] using h
  | @insert e E he ih =>
    have b (x : Config I) : boltzmann q (insert e E) x =
        (hstay q + hflip q * pair x e)*boltzmann q E x := by
      rw [boltzmann,prod_insert he]
      congr 1
      cases a : x e.1 <;> cases c : x e.2 <;>
        norm_num [hstay,hflip,pair,a,c,spin] <;> ring
    simp_rw [b,add_mul,mul_assoc]
    exact Walsh.plus (Walsh.scale (pos_h _ hq).2 ih)
      (Walsh.scale (pos_h _ hq).1 (edge_times e ih))

theorem half_as_boltz (q : ℝ) (hq : 1≤q) (E : Finset (I × I)) (x : Config I) :
    half q E x=boltzmann (Real.sqrt q) E x := by
  have hp := zero_lt_one.trans_le hq
  have k : boltzmann (Real.sqrt q) E x ^ 2 = boltzmann q E x := by
    unfold boltzmann
    rw [←prod_pow]
    apply prod_congr rfl
    intro i _
    split
    · exact Real.sq_sqrt hp.le
    · rw [inv_pow,Real.sq_sqrt hp.le]
  rw [half,←k,Real.sqrt_sq]
  apply prod_nonneg
  intro i _
  split <;> positivity

theorem half_preserves (q : ℝ) (hq : 1≤q) (E : Finset (I × I))
    {f : Config I → ℝ} (h : Walsh I f) :
    Walsh I (fun x => act x f (H q E)) := by
  have hs : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq
  simpa [act,H,Matrix.diagonal_apply,half_as_boltz q hq] using
    boltz_times _ hs E h

theorem base (t : ℝ) (x : Bool) :
    (∑ y : Bool, edge t x y)=1 ∧ (∑ y : Bool, edge t x y*spin y)=t*spin x := by
  cases x <;> norm_num [edge,spin,Fintype.sum_bool] <;> constructor <;> ring

theorem V_chi (t : ℝ) (S : Finset I) (x : Config I) :
    act x (chi S) (V t)=t^S.card*chi S x := by
  let f (i : I) (z : Bool) := edge t (x i) z * (if i ∈ S then spin z else 1)
  have h := prod_univ_sum (fun _ : I => (univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  have local_sum (i : I) : (∑ z, f i z) = if i ∈ S then t * spin (x i) else 1 := by
    by_cases a : i ∈ S
    · simp only [f,if_pos a]; exact (base t _).2
    · simp only [f,if_neg a,mul_one]; exact (base t _).1
  have split (z : Config I) : V t x z * chi S z = ∏ i, f i (z i) := by
    simp only [f, V, Matrix.of_apply,chi,color, prod_mul_distrib]
    rw [←prod_filter]
    simp
  rw [act,sum_congr rfl (fun z _ => split z),←h,prod_congr rfl (fun i _ => local_sum i),
    ←prod_filter,prod_mul_distrib,prod_const]
  simp [chi,color]

theorem V_preserves (t : ℝ) (ht : 0≤t) {f : Config I → ℝ} (h : Walsh I f) :
    Walsh I (fun x => act x f (V t)) := by
  induction h with
  | char S =>
    simp_rw [V_chi]
    exact Walsh.scale (pow_nonneg ht _) (Walsh.char _)
  | plus _ _ a b => simpa only [act,mul_add,sum_add_distrib] using Walsh.plus a b
  | @scale f r hr _ p =>
    simpa only [act,mul_left_comm r,mul_sum] using Walsh.scale hr p

theorem preserving (t q : ℝ) (ht : 0≤t) (hq : 1≤q) (E : Finset (I × I))
    {f : Config I → ℝ} (h : Walsh I f) :
    Walsh I (fun x => act x f (normT t q E)) := by

  have a := half_preserves _ hq E (V_preserves t ht (half_preserves _ hq E h))
  have b := Walsh.scale (show 0 ≤ (q^E.card)⁻¹ by positivity) a
  simp only [normT,T,act_smul,act_product,H] at b ⊢
  exact b

theorem cone_power (t q : ℝ) (ht : 0≤t) (hq : 1≤q) (E : Finset (I × I)) (n : ℕ)
    {f : Config I → ℝ} (h : Walsh I f) :
    Walsh I (fun x => act x f (normT t q E ^ n)) := by
  induction n with
  | zero => simpa only [pow_zero,act_one] using h
  | succ n ih =>
    simp only [pow_succ',act_product]
    exact preserving _ _ ht hq E ih

#print axioms half_preserves
#print axioms V_chi
#print axioms V_preserves
#print axioms cone_power
end
end Mirror149
