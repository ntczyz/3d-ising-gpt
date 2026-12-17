import Ray226
set_option autoImplicit false
namespace Infra226

theorem derivativeBand (f v : ℝ→ℝ) (a b : ℝ) (w : a<b)
    (g : ∀x, HasDerivAt f (v x) x) : ∃c∈Set.Ioo a b, f b-f a=(b-a)*v c := by
  obtain ⟨c,i,q⟩ := exists_hasDerivAt_eq_slope f v w
    (fun t _=>(g t).continuousAt.continuousWithinAt) (fun t _=>g t)
  exact ⟨c,i,by rw [q,mul_div_cancel₀ _ (sub_pos.mpr w).ne']⟩

theorem ratioMag (M V : ℝ→ℝ) (a b : ℝ) (p : 0<a) (q : a≤b)
    (h : ∀t,HasDerivAt M (V t) t) (g : ∀x y,0≤x → x≤y → V y≤V x)
    (i : M 0=0) : a*M b≤b*M a := by
  rcases q.eq_or_lt with r|r
  · exact le_of_eq (by rw [r])
  obtain ⟨x,j,k⟩ := derivativeBand M V 0 a p h
  obtain ⟨y,l,m⟩ := derivativeBand M V a b r h
  have s := g x y j.1.le (j.2.trans l.1).le
  rw [i,sub_zero,sub_zero] at k
  have z := mul_le_mul_of_nonneg_left s (mul_nonneg p.le (sub_nonneg.mpr r.le))
  linarith only [z,congrArg (fun t=>a*t) m,congrArg (fun t=>(b-a)*t) k]

theorem modTilt (P M V : ℝ→ℝ) (x h : ℝ) (p : 0<h)
    (q : ∀t,HasDerivAt P (M t) t) (m : ∀t,HasDerivAt M (V t) t) (z : M 0=0)
    (g : ∀a b,0≤a → a≤b → V b≤V a) (l : 0≤x) :
    P x-P h≤M h/(2*h)*(x^2-h^2) := by
  let f := fun t=>2*h*P t-M h*t^2
  let v := fun t=>2*h*M t-M h*(2*t)
  have a (t : ℝ) : HasDerivAt f (v t) t := by
    have j := ((q t).const_mul (2*h)).sub (((hasDerivAt_id' t).pow 2).const_mul (M h))
    simpa only [f,v,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using j
  have u : f x≤f h := by
    rcases lt_trichotomy x h with b|b|b
    · obtain ⟨y,i,w⟩ := derivativeBand f v x h b a
      have j := ratioMag M V y h (l.trans_lt i.1) i.2.le m g z
      have pv : 0≤v y := by dsimp only [v]; linarith only [j]
      exact sub_nonneg.mp (w.symm ▸ mul_nonneg (sub_nonneg.mpr b.le) pv)
    · rw [b]
    · obtain ⟨y,i,w⟩ := derivativeBand f v h x b a
      have j := ratioMag M V h y p i.1.le m g z
      have pv : v y≤0 := by dsimp only [v]; linarith only [j]
      exact sub_nonpos.mp (w.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b.le) pv)
  rw [div_mul_eq_mul_div,le_div_iff (by positivity)]
  dsimp only [f] at u
  linarith only [u]

#print axioms derivativeBand
#print axioms ratioMag
#print axioms modTilt
end Infra226
