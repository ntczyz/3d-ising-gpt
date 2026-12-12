import Growth148
import Mathlib.Algebra.Polynomial.Derivative

/-! Minimal-degree reduction for bounded-coefficient polynomial relations.
    A single assignment at which the expression is nonzero is sufficient.
    The auxiliary line is over the ring of formal real power series. -/
namespace Minimal148
open MovingPole148 Growth148 Finset Polynomial
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I]

def size : Relation I → ℕ
  | .con _ => 0
  | .var _ => 1
  | .add p q => max (size p) (size q)
  | .mul p q => size p + size q

-- Drop the entire product-rule branch when the differentiated
-- factor has no variables. This decreases the syntactic degree.
def diff (i : I) : Relation I → Relation I
  | .con _ => .con 0
  | .var j => if i=j then .con 1 else .con 0
  | .add p q => .add (diff i p) (diff i q)
  | .mul p q =>
    if size p=0 then .mul p (diff i q)
    else if size q=0 then .mul (diff i p) q
    else .add (.mul (diff i p) q) (.mul p (diff i q))

theorem decreases (i : I) (p : Relation I) : size (diff i p) ≤ size p - 1 := by
  induction p with
  | con => simp [size,diff]
  | var j => simp only [diff]; split <;> simp [size]
  | add p q hp hq => simp only [diff,size]; omega
  | mul p q hp hq =>
    simp only [diff]
    split_ifs <;> simp only [size] <;> omega

theorem bounded_zero : bounded (.con 0 : Relation I) :=
  ⟨1,one_pos,by intro k; simp⟩

theorem bounded_one : bounded (.con 1 : Relation I) := by
  refine ⟨1,one_pos,?_⟩
  intro k
  rw [PowerSeries.coeff_one]
  split <;> simp

theorem bounded_diff (i : I) (p : Relation I) (hb : bounded p) : bounded (diff i p) := by
  induction p with
  | con => exact bounded_zero
  | var j => rw [diff]; split; exact bounded_one; exact bounded_zero
  | add p q hp hq => exact ⟨hp hb.1,hq hb.2⟩
  | mul p q hp hq =>
    rw [diff]
    split_ifs
    · exact ⟨hb.1,hq hb.2⟩
    · exact ⟨hp hb.1,hb.2⟩
    · exact ⟨⟨hp hb.1,hb.2⟩,⟨hb.1,hq hb.2⟩⟩

theorem const_grad (f : I → Series) (i : I) (p : Relation I) (hp : size p=0) :
    grad f p i = 0 := by
  unfold grad
  induction p with
  | con => rfl
  | var => simp [size] at hp
  | add p q a b =>
    simp only [size] at hp
    rw [direction,a (by omega),b (by omega),add_zero]
  | mul p q a b =>
    simp only [size] at hp
    rw [direction,a (by omega),b (by omega),mul_zero,zero_mul,add_zero]

theorem ev_diff (f : I → Series) (i : I) (p : Relation I) :
    ev f (diff i p) = grad f p i := by
  induction p with
  | con => rfl
  | var => simp only [diff,grad,direction]; split <;> rfl
  | add p q hp hq => rw [diff,ev,hp,hq]; rfl
  | mul p q hp hq =>
    change ev f (diff i (.mul p q)) = grad f p i * ev f q + ev f p * grad f q i
    rw [diff]
    split_ifs with h g
    · rw [ev,hq,const_grad _ _ _ h,zero_mul,zero_add]
    · rw [ev,hp,const_grad _ _ _ g,mul_zero,add_zero]
    · rw [ev,ev,ev,hp,hq]

abbrev Poly := Polynomial Series

def line (f w : I → Series) : Relation I → Poly
  | .con c => C c
  | .var i => C (f i)+X*C (w i-f i)
  | .add p q => line f w p + line f w q
  | .mul p q => line f w p * line f w q

theorem endpoints (f w : I → Series) (p : Relation I) :
    eval 0 (line f w p) = ev f p ∧ eval 1 (line f w p) = ev w p := by
  induction p with
  | con => simp [line,ev]
  | var => simp [line,ev]
  | add p q hp hq => simp [line,ev,hp.1,hp.2,hq.1,hq.2]
  | mul p q hp hq => simp [line,ev,hp.1,hp.2,hq.1,hq.2]

theorem line_zero (f w : I → Series) (i : I) (p : Relation I) (hp : size p=0) :
    line f w (diff i p) = 0 := by
  induction p with
  | con => simp [line,diff]
  | var => simp [size] at hp
  | add p q a b =>
    simp only [size] at hp
    rw [diff,line,a (by omega),b (by omega),add_zero]
  | mul p q _ b =>
    simp only [size] at hp
    rw [diff,if_pos (by omega),line,b (by omega),mul_zero]

theorem line_product (f w : I → Series) (i : I) (p q : Relation I) :
    line f w (diff i (.mul p q)) =
    line f w (diff i p)*line f w q + line f w p*line f w (diff i q) := by
  rw [diff]
  split_ifs with h g
  · rw [line,line_zero _ _ _ _ h,zero_mul,zero_add]
  · rw [line,line_zero _ _ _ _ g,mul_zero,add_zero]
  · rfl

variable [Fintype I]

theorem chain (f w : I → Series) (p : Relation I) :
    derivative (line f w p) = ∑ i, line f w (diff i p)*C (w i-f i) := by
  induction p with
  | con => simp [line,diff]
  | var j =>
    simp [line,diff,derivative_mul,apply_ite,ite_mul]
  | add p q hp hq =>
    simp only [line,diff,map_add,hp,hq,add_mul,sum_add_distrib]
  | mul p q hp hq =>
    rw [line,derivative_mul,hp,hq,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [line_product]
    ring

local instance : CharZero Series := (PowerSeries.constantCoeff ℝ).charZero

/-- A relation not identically zero along a fixed formal line implies
    a relation with nonvanishing gradient at the given substitution. -/
theorem reduce (f w : I → Series) (p : Relation I) (hb : bounded p)
    (rel : ev f p = 0) (witness : ev w p ≠ 0) :
    ∃ q : Relation I, bounded q ∧ ev f q = 0 ∧ ∃ i, grad f q i ≠ 0 := by
  classical
  have hp : line f w p ≠ 0 := by
    intro bad
    apply witness
    rw [← (endpoints f w p).2,bad,eval_zero]
  let candidate := fun q : Relation I => bounded q ∧ ev f q = 0 ∧ line f w q ≠ 0
  have exists_degree : ∃ n, ∃ q : Relation I, candidate q ∧ size q = n :=
    ⟨size p,p,⟨hb,rel,hp⟩,rfl⟩
  obtain ⟨q,⟨bq,zero,nonzero⟩,degree⟩ := Nat.find_spec exists_degree
  refine ⟨q,bq,zero,?_⟩
  by_contra! singular
  have vanish (i : I) : line f w (diff i q) = 0 := by
    by_cases sz : size q = 0
    · exact line_zero _ _ _ _ sz
    have smaller : size (diff i q) < Nat.find exists_degree := by
      have bound := decreases i q
      omega
    by_contra hn
    apply Nat.find_min exists_degree smaller
    exact ⟨diff i q,⟨bounded_diff i q bq,(ev_diff f i q).trans (singular i),hn⟩,rfl⟩
  have flat : derivative (line f w q) = 0 := by simp [chain,vanish]
  have same := eq_C_of_derivative_eq_zero flat
  have at_zero := (endpoints f w q).1.trans zero
  rw [same,eval_C] at at_zero
  exact nonzero (same.trans (by rw [at_zero,map_zero]))

/-- No nontrivial bounded-coefficient expression vanishes on distinct
    Euler derivatives of the normalized moments. -/
theorem euler_free {a : ℕ → ℝ} (h : Moment a)
    (r : I → ℕ) (dist : Function.Injective r) {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation I) (hb : bounded p)
    (witness : ∃ w : I → Series, ev w p ≠ 0) :
    ev (jets a r) p ≠ 0 := by
  intro rel
  obtain ⟨w,hw⟩ := witness
  obtain ⟨q,hq,zero,nz⟩ := reduce _ w p hb rel hw
  exact euler_obstruction h r dist hc M fast q hq nz zero

/-- Equality on the Euler jets forces equality at every assignment. -/
theorem injective_eval {a : ℕ → ℝ} (h : Moment a)
    (r : I → ℕ) (dist : Function.Injective r) {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p q : Relation I) (hp : bounded p) (hq : bounded q)
    (eq : ev (jets a r) p = ev (jets a r) q) (w : I → Series) :
    ev w p = ev w q := by
  let sub : Relation I := .add p (.mul (.con (-1)) q)
  have b : bounded (.con (-1) : Relation I) := by
    refine ⟨1,one_pos,?_⟩
    intro k
    rw [map_neg,abs_neg,PowerSeries.coeff_one]
    split <;> simp
  have sub_ev (x : I → Series) : ev x sub = ev x p - ev x q := by
    simp [sub,ev,sub_eq_add_neg]
  by_contra bad
  exact euler_free h r dist hc M fast sub ⟨hp,b,hq⟩
    ⟨w,by rw [sub_ev]; exact sub_ne_zero.mpr bad⟩ (by rw [sub_ev,eq,sub_self])

#print axioms decreases
#print axioms chain
#print axioms reduce
#print axioms euler_free
#print axioms injective_eval
end
end Minimal148
