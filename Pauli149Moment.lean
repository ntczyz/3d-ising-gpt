import Pauli149Event
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def blank : Config I := fun _ => false

theorem act_product (x : Config I) (η : Config I → ℝ) (M N : Mat I) :
    act x η (M*N) = act x (fun y => act y η N) M := by
  simp only [act,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem act_one (x : Config I) (η : Config I → ℝ) : act x η 1=η x := by
  simp [act,Matrix.one_apply]

theorem undo (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (n : ℕ) :
    back t E ^ n * forward t E ^ n=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ' (forward _ _), ←mul_assoc, mul_assoc (back _ _ ^ n),
      back_forward t ht lt, mul_one, ih]

theorem eigen_power (t : ℝ) (E : Finset (I × I)) (η : Config I → ℝ) (α : ℝ)
    (eig : eigen t E η α) (n : ℕ) (x : Config I) :
    act x η (forward t E ^ n) = α^n*η x := by
  induction n generalizing x with
  | zero => rw [pow_zero,act_one,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ',act_product,pow_succ, mul_assoc,←eig]
    simp_rw [ih]
    simp only [act,mul_sum,mul_left_comm]

theorem act_word (x : Config I) (η : Config I → ℝ) (S : Finset I) :
    act x η (word S blank) = chi S x * η x := by
  have h : Tile148.flip blank x=x := by funext i; simp [Tile148.flip,blank]
  simp [act,word,h]

theorem conjugate_centered (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (η : Config I → ℝ) (α μ : ℝ) (eig : eigen t E η α) (n : ℕ) (x : Config I)
    (S : Finset I) :
    α^n * act x (fun y => (chi S y-μ)*η y) (back t E ^ n) =
      act x η (conj t E n S blank) - μ*η x := by
  have h := congrArg (act x η) (undo t ht lt E n)
  rw [act_product,act_one] at h
  simp_rw [eigen_power t E η α eig] at h
  rw [conj, mul_assoc,act_product]
  conv_rhs =>
    rhs
    rw [←h]
  simp_rw [act_product,act_word,eigen_power t E η α eig]
  simp only [act,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  ring

-- The positive norm on the non-symmetric transfer uses density E.
def moment (t : ℝ) (E : Finset (I × I)) (η : Config I → ℝ) (α μ : ℝ)
    (n : ℕ) (S : Finset I) :=
    ∑ x, plane t E x * (α^n * act x (fun y => (chi S y-μ)*η y) (back t E ^ n))^2

def centered (t : ℝ) (E : Finset (I × I)) (η : Config I → ℝ) (μ : ℝ)
    (n : ℕ) (S : Finset I) (x : Config I) :=
    act x η (conj t E n S blank)/η x - μ

theorem moment_eq (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (η : Config I → ℝ) (α μ : ℝ) (hη : ∀ x, 0 < η x)
    (eig : eigen t E η α) (n : ℕ) (S : Finset I) :
    moment t E η α μ n S =
      ∑ x, law t E η x * (centered t E η μ n S x)^2 := by
  apply sum_congr rfl
  intro x _
  rw [conjugate_centered _ ht lt E η α μ eig,law,centered,
    mul_assoc,←mul_pow,mul_sub,mul_div_cancel₀ _ (hη x).ne',mul_comm (η x) μ]

theorem gain_ratio (t : ℝ) (ht : 0<t) (lt : t<1) (m : ℕ) :
    gain t (Witness148.resting m) (2*m^2) (2*m^2+2*m) * ratio t^(2*m) =
    Witness148.witness t (ratio t) m := by
  rw [gain,pow_add,←mul_assoc,mul_assoc (Witness148.stay _ ^ _), ←mul_pow,
    (Witness148.factors _ ht lt).2.2.2.2, one_pow,mul_one,Witness148.witness,mul_pow,mul_assoc]

theorem pointwise (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (η : Config I → ℝ) (α μ : ℝ) (hα : 0<α) (hμ : 0 ≤ μ) (hη : ∀ x, 0 < η x)
    (eig : eigen t E η α) (m : ℕ) (S : Finset I) (X x : Config I)
    (r : Route E m S blank (Witness148.resting m) (2*m^2) (2*m^2+2*m) X)
    (last : (mark X).card≤2*m) (ok : ready E x m S blank) (hs : chi S x = -1) :
    (Witness148.witness t (ratio t) m)^2 ≤ (centered t E η μ m S x)^2 := by
  obtain ⟨rp,rl⟩ := ratio_pos t ht lt
  obtain ⟨ha,hb,_,hd,_⟩ := Witness148.factors _ ht lt
  have h := route_lower _ ht lt _ x η (fun y => (hη y).le) r ok
  rw [amp,hs,neg_one_mul] at h
  have low : ratio t^(2*m)*η x ≤ η (Tile148.flip X x) :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one rp.le rl last) (hη x).le)
      (eigen_ratio _ ht lt E η α hα hη eig X x)
  have h' := (mul_le_mul_of_nonneg_left low
    (show 0 ≤ gain t (Witness148.resting m) (2*m^2) (2*m^2+2*m) by unfold gain; positivity)).trans h
  rw [←mul_assoc,gain_ratio _ ht lt] at h'
  rw [←le_div_iff (hη x),neg_div] at h'
  rw [←neg_sq (centered _ _ _ _ _ _ _),centered]
  apply pow_le_pow_left (by unfold Witness148.witness; positivity)
  linarith only [h',hμ]

#print axioms undo
#print axioms conjugate_centered
#print axioms moment_eq
#print axioms pointwise
end
end Pauli149
