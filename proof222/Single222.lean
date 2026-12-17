import Chain222
set_option autoImplicit false
namespace Rays222
open Real
variable {v r x w : ℝ} {n : ℕ}

theorem digits (a : 0<v) (b : v<1) (u : digit v w) :
    v^4≤w ∧ w≤(v^4)⁻¹ ∧ (w≤v^2 ∨ 1≤w) := by
  have h : v^2<1 := by nlinarith
  have t : v^4<v^2 := by linarith only [mul_lt_mul_of_pos_left h (pow_pos a 2)]
  have k : 1<(v^2)⁻¹ := by rw [←one_div,one_lt_div (by positivity)];exact h
  have f : (v^2)⁻¹<(v^4)⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt (pow_pos a 4) t
  rcases u with rfl|rfl|rfl|rfl|rfl
  · exact ⟨le_rfl,by linarith,Or.inl t.le⟩
  · exact ⟨t.le,by linarith,Or.inl le_rfl⟩
  · exact ⟨by linarith,by linarith,Or.inr le_rfl⟩
  · exact ⟨by linarith,f.le,Or.inr k.le⟩
  · exact ⟨by linarith,le_rfl,Or.inr (k.trans f).le⟩

theorem enclosure (a : 0<v) (q : v<r) (h : r<1) (e : step v (v^4*r)=r)
    (u : law v n x) : r<x ∧ x<r⁻¹ := by
  have g := a.trans q
  have b := q.trans h
  obtain ⟨z,eLen,ok,rfl⟩ := u
  clear eLen
  induction z with
  | nil => exact band a q h e
  | cons w z ih =>
    obtain ⟨l,j⟩ := ih (fun y hy=>ok _ (List.mem_cons_of_mem _ hy))
    obtain ⟨t,d,_⟩ := digits a b (ok _ (List.mem_cons_self _ _))
    have m := (pow_pos a 4).trans_le t
    have p := g.trans l
    have s : step v ((v^4)⁻¹*r⁻¹)=r⁻¹ := by rw [←mul_inv,flipEdge a (by positivity),e]
    have k : v^4*r<w*chain v z (step v v) :=
      (mul_le_mul_of_nonneg_right t g.le).trans_lt (mul_lt_mul_of_pos_left l m)
    have f : w*chain v z (step v v)<(v^4)⁻¹*r⁻¹ :=
      (mul_lt_mul_of_pos_left j m).trans_le (mul_le_mul_of_nonneg_right d (by positivity))
    have lo : step v (v^4*r)<step v (w*chain v z (step v v)) :=
      ordered (stepGood a b star) (by positivity) k
    have hi : step v (w*chain v z (step v v))<step v ((v^4)⁻¹*r⁻¹) :=
      ordered (stepGood a b star) (by positivity) f
    rw [e] at lo
    rw [s] at hi
    exact ⟨lo,hi⟩

theorem singleGap (a : 0<v) (q : v<r) (j : r<1) :
    step v (v^2*r⁻¹) < step v r := by
  have g := a.trans q
  apply ordered (stepGood a (q.trans j) star) (by positivity)
  rw [←div_eq_mul_inv,div_lt_iff g]
  nlinarith

theorem defect (a : 0<v) (q : v<r) (h : r<1) (e : step v (v^4*r)=r)
    (u : law v (n+1) x) : x<step v (v^2*r⁻¹) ∨ step v r<x := by
  obtain ⟨z,l,ok,rfl⟩ := u
  cases z with
  | nil => simp at l
  | cons w z =>
    have H := ok _ (List.mem_cons_self _ _)
    have b := q.trans h
    have t := stepGood a b star
    have i := a.trans q
    have j := digit.pos a H
    obtain ⟨k,y⟩ := enclosure a q h e (show law v n (chain v z (step v v)) from
      ⟨z, by simpa using l, fun x hx=>ok _ (List.mem_cons_of_mem _ hx), rfl⟩)
    have p := i.trans k
    rw [chain]
    rcases (digits a b H).2.2 with d|d
    · left
      exact ordered t (by positivity) ((mul_lt_mul_of_pos_left y j).trans_le
        (mul_le_mul_of_nonneg_right d (by positivity)))
    · exact Or.inr (ordered t i (k.trans_le (le_mul_of_one_le_left p.le d)))

#print axioms digits
#print axioms enclosure
#print axioms singleGap
#print axioms defect
end Rays222
