import Damp216
namespace AllOrders216
open Finset Filter
noncomputable section

def clipped (l u a : ℝ) := min u (max l a)

theorem clipping (a b l u : ℝ) (h : l≤b) (k : b≤u) :
    l≤clipped l u a ∧ clipped l u a≤u ∧ |clipped l u a-b| ≤ min (u-l) |a-b| := by
  have p : l≤clipped l u a := le_min (h.trans k) (le_max_left _ _)
  have q : clipped l u a≤u := min_le_left _ _
  refine ⟨p,q,le_min (abs_le.mpr ⟨by linarith,by linarith⟩) ?_⟩
  unfold clipped
  rcases le_total a l with t|t
  · rw [max_eq_left t,min_eq_right (h.trans k),abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (t.trans h))]
    linarith
  rw [max_eq_right t]
  rcases le_total a u with w|w
  · rw [min_eq_right w]
  rw [min_eq_left w,abs_of_nonneg (sub_nonneg.mpr k),
    abs_of_nonneg (sub_nonneg.mpr (k.trans w))]
  linarith

theorem positiveRelative (a b x A ε δ : ℝ) (l : 0≤x) (u : x≤1) (s : minFault x≤b)
    (v : b≤minFault x+A*x^5) (g : b≤1/2) (h : |a-b|≤ε) (d : 0<δ)
    (w : ε≤A*δ^5) (z : 0≤A) :
    0≤clipped (minFault x) (min (1/2) (minFault x+A*x^5)) a ∧
    clipped (minFault x) (min (1/2) (minFault x+A*x^5)) a≤1/2 ∧
    |clipped (minFault x) (min (1/2) (minFault x+A*x^5)) a-b| ≤ 2*A*δ^2*b := by
  obtain ⟨j,k,e⟩ := clipping a b _ _ s (le_min g v)
  obtain ⟨p,_,q,_⟩ := minFault_bound _ l u
  refine ⟨p.trans j,k.trans (min_le_left _ _),e.trans ?_⟩
  have B := mul_le_mul_of_nonneg_left (q.trans s) (show 0≤2*A*δ^2 by positivity)
  rcases le_total x δ with r|r
  · apply le_trans (min_le_left _ _)
    have f := min_le_right (1/2:ℝ) (minFault x+A*x^5)
    have t := mul_le_mul_of_nonneg_left (pow_le_pow_left l r 2)
      (show 0≤A*x^3 by positivity)
    linarith only [f,t,B]
  apply le_trans (min_le_right _ _)
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left d.le r 3)
    (show 0≤A*δ^2 by positivity)
  linarith only [B,t,h,w]

theorem perPin (n : ℕ) (p a : ℕ→ℝ) (e : ℝ) (_he : 0≤e)
    (h : ∀ i<n,0≤a i∧a i≤1∧0≤p i∧p i≤1∧|a i-p i|≤e*(1-p i)) :
    |(∏ i∈range n,a i)-(∏ i∈range n,p i)| ≤ e*(1-∏ i∈range n,p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    obtain ⟨a0,a1,_p0,_,f⟩ := h n (by omega)
    have r : 0≤∏ i∈range n,p i := prod_nonneg
      (fun i hi => (h i (by have := mem_range.mp hi;omega)).2.2.1)
    rw [prod_range_succ,prod_range_succ,show
      (∏i∈range n,a i)*a n-(∏i∈range n,p i)*p n=
      ((∏i∈range n,a i)-(∏i∈range n,p i))*a n+(∏i∈range n,p i)*(a n-p n) by ring]
    apply le_trans (abs_add _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg a0,abs_of_nonneg r]
    apply le_trans (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) a1).trans ih)
      (mul_le_mul_of_nonneg_left f r))
    exact le_of_eq (by ring)

theorem gradAtom (b : ℝ) (n : ℕ) (l : 0≤b) (r : b≤1) :
    ((n:ℝ)+1)*b*(1-b)^n≤1 := by
  have v := sub_nonneg.mpr r
  have q : ((n:ℝ)+1)*b*(1-b)^n+(1-b)^(n+1)≤1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ _ (n+1)]
      have w := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one v (by linarith) (show n≤n+1 by omega))
        (show 0≤((n:ℝ)+1)*b by positivity)
      linarith only [ih,w]
  linarith only [q,pow_nonneg v (n+1)]

theorem signedAtom (x A p : ℝ) (n : ℕ) (l : 0≤x) (r : x≤1) (z : 0≤A)
    (u : p≤(minFault x+A*x^5)*(1-minFault x)^n) :
    ((n:ℝ)+1)*p≤1+2*A := by
  obtain ⟨b,y,c,_⟩ := minFault_bound x l r
  have f := y.trans (pow_le_one 3 l r)
  have g : minFault x+A*x^5≤ (1+2*A)*minFault x := by
    have e := pow_le_pow_of_le_one l r (show 3≤5 by decide)
    linarith only [mul_le_mul_of_nonneg_left (show x^5≤2*minFault x by linarith) z]
  have w := u.trans (mul_le_mul_of_nonneg_right g (pow_nonneg (sub_nonneg.mpr f) n))
  linarith only [mul_le_mul_of_nonneg_left w (show 0≤(n:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left (gradAtom _ n b f) (show 0≤1+2*A by positivity)]

#print axioms clipping
#print axioms positiveRelative
#print axioms perPin
#print axioms gradAtom
#print axioms signedAtom
end
end AllOrders216
