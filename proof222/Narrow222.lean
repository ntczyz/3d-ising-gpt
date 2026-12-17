import Chain222
set_option autoImplicit false
namespace Rays222
variable {v x y : ℝ}

theorem narrow (a : 0<v) (c : v<1) (b : 0<x) (d : x≤y) :
    step v y/step v x-1≤(1-v)/(1+v)*(y/x-1) := by
  have py := b.trans_le d
  have e : x*(1+v)^2≤(v*y+1)*(x+v) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d a.le)
      (show 0≤x+v by positivity)
    linarith only [h,mul_nonneg a.le (sq_nonneg (x-1))]
  have m : ∀ z : ℝ,0<z → step v z=(1*z+v)/(v*z+1) := by
    intros;unfold step;rw [one_mul,add_comm (v*_)]
  have r := ratio zero_lt_one a.le a.le zero_lt_one m b py
  apply (mul_le_mul_right (show 0<(v*y+1)*(1*x+v) by positivity)).mp
  rw [r,one_mul,show y/x-1=(y-x)/x by rw [sub_div,div_self b.ne']]
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (sub_nonneg.mpr c.le) (sub_nonneg.mpr d))]

theorem tower (a : 0<v) (b : v<1) (w : List ℝ) (q : ∀z∈w, digit v z)
    (k : 0<x) (t : x<y) :
    0<chain v w x ∧ chain v w x<chain v w y ∧
    chain v w y/chain v w x-1≤((1-v)/(1+v))^w.length*(y/x-1) := by
  induction w with
  | nil => simpa [chain] using And.intro k t
  | cons w ws ih =>
    have p := digit.pos a (q _ (List.mem_cons_self _ _))
    obtain ⟨h,i,j⟩ := ih (fun z hz=> q _ (List.mem_cons_of_mem _ hz))
    have u := mul_pos p h
    have l := mul_lt_mul_of_pos_left i p
    simp only [chain,List.length_cons]
    refine ⟨stepPos a u,ordered (stepGood a b star) u l,?_⟩
    apply (narrow a b u l.le).trans
    rw [mul_div_mul_left _ _ p.ne',pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left j (div_nonneg (sub_nonneg.mpr b.le) (by positivity))

#print axioms narrow
#print axioms tower
end Rays222
