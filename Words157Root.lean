import Words157Shift
noncomputable section
namespace Words157

theorem neg_strict {x y : ℝ} (h : 0<x) (e : x<y) :
    x^7*evalN negativeHead y < y^7*evalN negativeHead x := by
  let t := [1344,15888,123280,687912,2783616,7117712]
  change x^7 * evalN (56::t) y < y^7 * evalN (56::t) x
  change x^7*((56:ℝ)+y*evalN t y) < y^7*((56:ℝ)+x*evalN t x)
  rw [mul_add,mul_add]
  apply add_lt_add_of_lt_of_le
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_left e h.le (by norm_num : (7:ℕ)≠0))
      (by norm_num)
  · have k := weighted_mono t h e
    rw [show t.length=6 from rfl] at k
    convert mul_le_mul_of_nonneg_left k (mul_pos h (h.trans e)).le using 1 <;> ring

theorem order {x y : ℝ} (h : 1<x) (e : x<y) :
    residual x * (y-1)^7 < residual y * (x-1)^7 := by
  have xp := sub_pos.mpr h
  have yp := sub_pos.mpr (h.trans e)
  have le : x-1<y-1 := sub_lt_sub_right e 1
  have k := mul_le_mul_of_nonneg_left (evalN_mono positiveTail xp.le le.le)
    (mul_pos (pow_pos xp 7) (pow_pos yp 7)).le
  have m := neg_strict xp le
  have a := shifted (x-1)
  have b := shifted (y-1)
  rw [show 1+(x-1)=x by ring] at a
  rw [show 1+(y-1)=y by ring] at b
  rw [a,b]
  linarith only [k,m]

theorem unique {x y : ℝ} (h : 1<x) (k : 1<y) (a : residual x=0) (b : residual y=0) :
    x=y := by
  rcases lt_trichotomy x y with e | e | e
  · have z := order h e
    rw [a,b,zero_mul,zero_mul] at z
    exact z.false.elim
  · exact e
  · have z := order k e
    rw [a,b,zero_mul,zero_mul] at z
    exact z.false.elim

theorem bracket : ∃ x : ℝ, 2846/2329 ≤ x ∧ x ≤ 2279/1865 ∧ residual x=0 := by
  have c : Continuous residual := by unfold residual; continuity
  have l : residual (2846/2329) < 0 := by norm_num [residual]
  have r : 0 < residual (2279/1865) := by norm_num [residual]
  obtain ⟨x,⟨u,v⟩,a⟩ := intermediate_value_Icc (by norm_num : (2846:ℝ)/2329≤2279/1865)
    c.continuousOn (show (0:ℝ) ∈ _ from ⟨l.le,r.le⟩)
  exact ⟨x,u,v,a⟩

theorem exceptional : ∃! x : ℝ, 1<x ∧ residual x=0 := by
  obtain ⟨x,l,_,a⟩ := bracket
  have p := lt_of_lt_of_le (by norm_num : (1:ℝ)<2846/2329) l
  exact ⟨x,⟨p,a⟩,fun y hy => unique hy.1 p hy.2 a⟩

theorem half {q : ℝ} (h : 1<q) (w : q^8=3) : residual q ≠ 0 := by
  obtain ⟨x,l,_,a⟩ := bracket
  have p := lt_of_lt_of_le (by norm_num : (1:ℝ)<2846/2329) l
  intro e
  rw [←unique h p e a] at l
  have k := pow_le_pow_left (by norm_num : (0:ℝ)≤2846/2329) l 8
  rw [w] at k
  norm_num at k

#print axioms unique
#print axioms bracket
#print axioms exceptional
#print axioms half
end Words157
