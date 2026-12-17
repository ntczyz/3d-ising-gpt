import Triple221
set_option autoImplicit false
namespace Interval221
variable {S : ℝ→Prop} {r a b δ : ℝ}

theorem sweepOne (g : Grid S δ a b) (p : 0<r) (s : r≤1/10)
    (u : 0≤a) (v : b≤1) (z w : ℝ) (hz : S z) (hw : S w)
    (z0 : 0≤z) (z1 : z≤1) (w0 : 0≤w) (w1 : w≤1) :
    Grid (combine S r) (r*δ) (ternary r a z w) (ternary r b z w) := by
  apply g.map (fun x=>ternary r x z w) _ _ p.le
  · exact fun x _ _ sx=>⟨x,z,w,sx,hz,hw,rfl⟩
  intro x y j k l
  obtain ⟨e,f⟩ := ternary_gain _ _ _ _ _ p s (le_trans u j) k (le_trans l v) z0 z1 w0 w1
  exact ⟨le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr k)) e,f⟩

theorem chainSpan (g : Grid S δ a b) (p : 0<r) (s : r≤1/10) (u : 0≤a) (v : b≤1) :
    Grid (combine S r) (r*δ) (ternary r a a a) (ternary r b b b) := by
  have a1 := le_trans g.ordered v
  have b0 := le_trans u g.ordered
  obtain ⟨x,y⟩ := g.endpoints
  have l := sweepOne g p s u v a a x x u a1 u a1
  have m := sweepOne g p s u v b a y x b0 v u a1
  have n := sweepOne g p s u v b b y y b0 v b0 v
  rw [ternarySym _ _ _ _ p.le u b0 u] at m
  rw [ternarySym _ _ _ _ p.le u b0 b0] at n
  have h : ternary r b a b=ternary r b b a := by unfold ternary;rw [P_comm (r*a) (r*b)]
  rw [h] at n
  exact (l.join m).join n

theorem first (x : 0≤a) (y : a<b) (z : b≤1) (j : S a) (k : S b) : loose S 1 :=
  ⟨a,b,b-a,x,y,z,.step j k y.le le_rfl,by rw [one_mul]⟩

theorem halve {e : ℝ} (p : 0<r) (s : r≤1/10) (u : 0≤e) (h : loose S e) :
    loose (combine S r) (e/2) := by
  obtain ⟨a,b,d,x,y,z,g,k⟩ := h
  have l := span _ _ _ p s x y.le z
  have q := (ternaryCap _ _ p s x (le_trans y.le z)).1
  have f := (ternaryCap _ _ p s (le_trans x y.le) z).2
  have v := mul_pos (show 0<2*r by positivity) (sub_pos.mpr y)
  refine ⟨_,_,_,q,sub_pos.mp (lt_of_lt_of_le v l),le_trans f (by norm_num),
    chainSpan g p s x z,?_⟩
  linarith only [mul_le_mul_of_nonneg_left k p.le,mul_le_mul_of_nonneg_left l u]

def grown (S : ℝ→Prop) : List ℝ → ℝ→Prop
 | [] => S
 | x::xs => combine (grown S xs) x

theorem repeatedHalves (l : List ℝ) (p : ∀r∈l,0<r∧r≤1/10) (h : loose S 1) :
    loose (grown S l) ((1/2)^l.length) := by
  induction l with
  | nil => simpa [grown]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := p _ (List.mem_cons_self _ _)
    have g := ih (fun r j=>p r (List.mem_cons_of_mem _ j))
    rw [grown,List.length_cons,pow_succ,←div_eq_mul_one_div]
    exact halve a b (by positivity) g

#print axioms sweepOne
#print axioms chainSpan
#print axioms first
#print axioms halve
#print axioms repeatedHalves
end Interval221
