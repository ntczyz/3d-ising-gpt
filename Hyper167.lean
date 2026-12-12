import Gate166Closed
open Gate165 Vacuum166 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Hyper167

/-- Effective field multiplier for one of the three axes i = 1,3,7. -/
def h (s : Bool) (i j : Port) : ℕ :=
  if s then 2 else if j=0 ∨ j=i then 4 else 0

def C (K : ℝ) (b : Bool) (n : ℕ) : ℝ :=
  if b then sinh ((n:ℝ)*K) else cosh ((n:ℝ)*K)

def weight (K : ℝ) (s : Bool) (d j : Port) : ℝ :=
  C K (fx d) (h s 1 j) * C K (fy d) (h s 3 j) * C K (fz d) (h s 7 j)

theorem plus (K : ℝ) : cosh K * (1+tanh K) = exp K := by
  simpa [spin] using (physical_edge K false false).symm

theorem minus (K : ℝ) : cosh K * (1-tanh K) = exp (-K) := by
  simpa [spin,sub_eq_add_neg] using (physical_edge K false true).symm

theorem powered (K : ℝ) (s : Bool) (i j : Port) :
    cosh K ^ 4 * G (tanh K) s i j = exp ((h s i j:ℝ)*K) := by
  have normal (u v : ℕ) (q : u+v=4) :
      cosh K ^ 4 * ((1+tanh K)^u * (1-tanh K)^v) =
      exp ((u:ℝ)*K+(v:ℝ)*(-K)) := by
    rw [←q,pow_add,mul_mul_mul_comm,←mul_pow,←mul_pow,plus,minus,
        exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  cases s
  · by_cases z : j=0 ∨ j=i
    · simpa [G,h,z] using normal 4 0 rfl
    · simpa [G,h,z] using normal 2 2 rfl
  · have p : (3:ℝ)*K + 1*(-K) = 2*K := by ring
    simpa only [G,h,if_true,Nat.cast_ofNat,Nat.cast_one,pow_one,p] using normal 3 1 rfl

theorem axis (K : ℝ) (s b : Bool) (i j : Port) :
    cosh K ^ 4 * half (tanh K) s b i j = C K b (h s i j) := by
  have m : cosh K ^ 4 * G (-(tanh K)) s i j = exp (-((h s i j:ℝ)*K)) := by
    simpa [tanh_neg,cosh_neg] using powered (-K) s i j
  have e := congrArg (fun x => cosh K^4*x) (eval_half (tanh K) s b i j)
  dsimp only at e
  rw [mul_add,mul_left_comm _ (spin b),powered,m,mul_left_comm _ (2:ℝ)] at e
  cases b <;> simp only [C,spin,Bool.false_eq_true,if_false,if_true,Real.cosh_eq,Real.sinh_eq,
    one_mul,neg_mul,←sub_eq_add_neg] at e ⊢ <;> rw [e] <;> ring

theorem normalized (K : ℝ) (s : Bool) (d j : Port) :
    cosh K^12 * triple (tanh K) s d j = weight K s d j := by
  rw [triple,weight,←axis,←axis,←axis]
  ring

def raw (K : ℝ) (x : State Port) (r : Grid166.Tag) : ℝ :=
  if p : chi x Vacuum166.all=1 then weight K r.1 (Grid166.realize x p).choose r.2 else 0

theorem local_weight (K : ℝ) {x : State Port} {d : Port} (q : ok x d) (r : Grid166.Tag) :
    (16*cosh K^12)*Grid166.amplitude (tanh K) x (Grid166.mask r) = weight K r.1 d r.2 := by
  rw [Grid166.local_cost _ q,←normalized]
  ring

theorem from_amplitude (K : ℝ) (x : State Port) (r : Grid166.Tag) :
    (16*cosh K^12)*Grid166.amplitude (tanh K) x (Grid166.mask r) = raw K x r := by
  by_cases p : chi x Vacuum166.all=1
  · rw [raw,dif_pos p]
    exact local_weight K (Grid166.realize x p).choose_spec r
  · obtain ⟨a,g⟩ := Grid166.sign_choice x Vacuum166.all
    cases a
    · exact False.elim (p g)
    · simp [raw,p,Grid166.amplitude,g,spin]

theorem raw_of_ok (K : ℝ) {x : State Port} {d : Port} (q : ok x d) (r : Grid166.Tag) :
    raw K x r = weight K r.1 d r.2 := by
  rw [←from_amplitude,local_weight K q]

theorem local_sum (K : ℝ) (x : State Port) :
    (16*cosh K^12)*cube (tanh K) x =
      ∑ r : Grid166.Tag,raw K x r * chi (Grid166.mask r) x := by
  rw [Grid166.local_terms,mul_sum]
  exact sum_congr rfl (fun r _ => by rw [←mul_assoc,from_amplitude])

#print axioms axis
#print axioms normalized
#print axioms from_amplitude
#print axioms local_sum
end Hyper167
