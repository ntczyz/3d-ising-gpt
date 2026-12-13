import Shell186Valued
namespace Temp186
open MovingPole148 Finset Polynomial
open scoped BigOperators
noncomputable section

variable {R I : Type*} [CommRing R] [DecidableEq I] {v : Gauge R}

def size : Relation R I → ℕ
  | .con _ => 0
  | .var _ => 1
  | .add p q => max (size p) (size q)
  | .mul p q => size p + size q

-- Drop the entire product-rule branch when the differentiated
-- factor has no variables. This decreases the syntactic degree.
def diff (i : I) : Relation R I → Relation R I
  | .con _ => .con 0
  | .var j => if i=j then .con 1 else .con 0
  | .add p q => .add (diff i p) (diff i q)
  | .mul p q =>
    if size p=0 then .mul p (diff i q)
    else if size q=0 then .mul (diff i p) q
    else .add (.mul (diff i p) q) (.mul p (diff i q))

theorem decreases (i : I) (p : Relation R I) : size (diff i p) ≤ size p - 1 := by
  induction p with
  | con => simp [size,diff]
  | var j => simp only [diff]; split <;> simp [size]
  | add p q hp hq => simp only [diff,size]; omega
  | mul p q hp hq =>
    simp only [diff]
    split_ifs <;> simp only [size] <;> omega

theorem bounded_zero (v : Gauge R) : bounded v (.con 0 : Relation R I) :=
  ⟨1,one_pos,by intro k; simp [v.zero]⟩

theorem bounded_one (v : Gauge R) : bounded v (.con 1 : Relation R I) := by
  refine ⟨1,one_pos,?_⟩
  intro k
  rw [PowerSeries.coeff_one]
  split <;> simp [v.zero,v.one]

theorem bounded_diff (i : I) (p : Relation R I) (hb : bounded v p) : bounded v (diff i p) := by
  induction p with
  | con => exact bounded_zero v
  | var j => rw [diff]; split; exact bounded_one v; exact bounded_zero v
  | add p q hp hq => exact ⟨hp hb.1,hq hb.2⟩
  | mul p q hp hq =>
    rw [diff]
    split_ifs
    · exact ⟨hb.1,hq hb.2⟩
    · exact ⟨hp hb.1,hb.2⟩
    · exact ⟨⟨hp hb.1,hb.2⟩,⟨hb.1,hq hb.2⟩⟩

theorem const_grad (f : I → (PowerSeries R)) (i : I) (p : Relation R I) (hp : size p=0) :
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

theorem ev_diff (f : I → (PowerSeries R)) (i : I) (p : Relation R I) :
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

abbrev Poly (R : Type*) [CommRing R] := Polynomial (PowerSeries R)

def line (f w : I → (PowerSeries R)) : Relation R I → Poly R
  | .con c => C c
  | .var i => C (f i)+X*C (w i-f i)
  | .add p q => line f w p + line f w q
  | .mul p q => line f w p * line f w q

theorem endpoints (f w : I → (PowerSeries R)) (p : Relation R I) :
    eval 0 (line f w p) = ev f p ∧ eval 1 (line f w p) = ev w p := by
  induction p with
  | con => simp [line,ev]
  | var => simp [line,ev]
  | add p q hp hq => simp [line,ev,hp.1,hp.2,hq.1,hq.2]
  | mul p q hp hq => simp [line,ev,hp.1,hp.2,hq.1,hq.2]

theorem line_zero (f w : I → (PowerSeries R)) (i : I) (p : Relation R I) (hp : size p=0) :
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

theorem line_product (f w : I → (PowerSeries R)) (i : I) (p q : Relation R I) :
    line f w (diff i (.mul p q)) =
    line f w (diff i p)*line f w q + line f w p*line f w (diff i q) := by
  rw [diff]
  split_ifs with h g
  · rw [line,line_zero _ _ _ _ h,zero_mul,zero_add]
  · rw [line,line_zero _ _ _ _ g,mul_zero,add_zero]
  · rfl

variable [Fintype I]

theorem chain (f w : I → (PowerSeries R)) (p : Relation R I) :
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

variable [CharZero R] [IsDomain R]
local instance : CharZero (PowerSeries R) := (PowerSeries.constantCoeff R).charZero

/-- A relation not identically zero along a fixed formal line implies
    a relation with nonvanishing gradient at the given substitution. -/
theorem reduce (f w : I → (PowerSeries R)) (p : Relation R I) (hb : bounded v p)
    (rel : ev f p = 0) (witness : ev w p ≠ 0) :
    ∃ q : Relation R I, bounded v q ∧ ev f q = 0 ∧ ∃ i, grad f q i ≠ 0 := by
  classical
  have hp : line f w p ≠ 0 := by
    intro bad
    apply witness
    rw [← (endpoints f w p).2,bad,eval_zero]
  let candidate := fun q : Relation R I => bounded v q ∧ ev f q = 0 ∧ line f w q ≠ 0
  have exists_degree : ∃ n, ∃ q : Relation R I, candidate q ∧ size q = n :=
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

#print axioms reduce
end
end Temp186
