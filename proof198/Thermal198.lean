import Gain198
namespace Ferro198
open Finset GraphSources105 Real
open scoped BigOperators
noncomputable section
variable {V I J : Type*} [Fintype V] [DecidableEq V]

theorem tanh_bounds {K : ℝ} (hk : 0≤K) : 0≤tanh K ∧ tanh K<1 := by
  rw [tanh_eq_sinh_div_cosh]
  constructor
  · rw [sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
      (by norm_num)) (cosh_pos _).le
  · rw [div_lt_one (cosh_pos _),sinh_eq,cosh_eq]
    linarith [exp_pos (-K)]

theorem tanh_positive {K : ℝ} (hk : 0<K) : 0<tanh K := by
  rw [tanh_eq_sinh_div_cosh,sinh_eq]
  exact div_pos (div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith)))
      (by norm_num)) (cosh_pos _)

theorem factor (K : ℝ) (p : V → ℕ) (σ : V → Bool) :
    exp (K*chi p σ) = cosh K * (1+tanh K*chi p σ) := by
  obtain h|h := (mul_eq_zero.mp
    (show (chi p σ-1)*(chi p σ- -1)=0 by nlinarith [chi_sq p σ]))
  · rw [sub_eq_zero.mp h,add_comm]
    simpa only [Incident102.sign, if_true, mul_one] using physical_bond K true true
  · rw [sub_eq_zero.mp h,add_comm]
    simpa [Incident102.sign] using physical_bond K true false

def insertAll (w : Weight V) (E : Finset I) (p : I → V → ℕ) (s : ℝ) : Weight V :=
  fun σ => w σ * ∏ i ∈ E, (1+s*chi (p i) σ)

theorem step [DecidableEq I] (w : Weight V) (E : Finset I) (p : I → V → ℕ)
    (s : ℝ) (i : I) (hi : i∉E) :
    insertAll w (insert i E) p s = bond (insertAll w E p s) s (p i) := by
  funext σ
  simp only [insertAll,bond,prod_insert hi]
  ring

theorem add_all (w : Weight V) (E : Finset I) (p : I → V → ℕ)
    (s : ℝ) (hs : 0≤s) (ls : s<1) : Grows w (insertAll w E p s) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have e : insertAll w ∅ p s=w := by funext σ; simp [insertAll]
    rw [e]; exact Grows.refl
  | @insert i E hi ih =>
    rw [step _ _ _ _ _ hi]
    exact Grows.more ih _ _ hs ls

theorem can_all (w : Weight V) (hw : Ferro w) (E : Finset I) (p : I → V → ℕ)
    (s : ℝ) (hs : 0≤s) (ls : s<1) (i : I) (hi : i∈E) :
    CanCut (insertAll w E p s) s (p i) := by
  classical
  exact ⟨insertAll w (E.erase i) p s,ferro_grows hw (add_all _ _ _ _ hs ls),
    by simpa only [insert_erase hi] using step w (E.erase i) p s i (not_mem_erase _ _)⟩

def thermal (E : Finset I) (p : I → V → ℕ) (K : ℝ)
    (H : Finset J) (r : J → V → ℕ) (h : ℝ) : Weight V :=
  fun σ => exp (K*(∑ i ∈ E,chi (p i) σ)+h*(∑ j ∈ H,chi (r j) σ))

def base (E : Finset I) (p : I → V → ℕ) (K : ℝ) :=
  insertAll (fun _ => 1) E p (tanh K)

theorem phys (E : Finset I) (p : I → V → ℕ) (K : ℝ) (H : Finset J) (r : J → V → ℕ)
    (h : ℝ) (σ : V → Bool) :
    thermal E p K H r h σ =
    (cosh K^E.card*cosh h^H.card)*insertAll (base E p K) H r (tanh h) σ := by
  simp only [thermal,exp_add,mul_sum,exp_sum,factor,prod_mul_distrib,prod_const,
    base,insertAll]
  ring

theorem measured (E : Finset I) (p : I → V → ℕ) (K : ℝ) (H : Finset J)
    (r : J → V → ℕ) (h : ℝ) (a : V → ℕ) :
    mean (thermal E p K H r h) a =
    mean (insertAll (base E p K) H r (tanh h)) a := by
  unfold mean Z mom
  simp_rw [phys,mul_left_comm (chi _ _) (cosh K^E.card*cosh h^H.card),←mul_sum]
  exact mul_div_mul_left _ _ (by positivity)

theorem real_compare (E : Finset I) (p : I → V → ℕ) (K : ℝ) (hk : 0<K)
    (H : Finset J) (r : J → V → ℕ) (h : ℝ) (hh : 0≤h)
    (L : List (V → ℕ)) (sub : ∀ b ∈ L, ∃ i ∈ E,p i=b) :
    let g := fun b => mean (thermal E p K H r h) b - mean (thermal E p K H r 0) b
    0≤g L.sum ∧ g L.sum ≤ price (tanh K) g L := by
  have e (a : V → ℕ) : mean (thermal E p K H r 0) a = mean (base E p K) a := by
    have z : insertAll (base E p K) H r (tanh 0)=base E p K := by
      funext σ
      simp [insertAll]
    rw [measured,z]
  simp only [measured E p K H r h,e]
  obtain ⟨ht,lt⟩ := tanh_bounds hk.le
  obtain ⟨hs,ls⟩ := tanh_bounds hh
  have hw : Ferro (base E p K) := ferro_grows Ferro.init (add_all _ _ _ _ ht lt)
  have ag := add_all (base E p K) H r _ hs ls
  refine ⟨sub_nonneg.mpr (grows hw ag _),compare (tanh_positive hk) lt hw L ?_ ag⟩
  intro b hb
  obtain ⟨i,hi,rfl⟩ := sub b hb
  exact can_all _ Ferro.init E p _ ht lt i hi

#print axioms factor
#print axioms can_all
#print axioms phys
#print axioms measured
#print axioms real_compare
end
end Ferro198
