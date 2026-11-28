import LogAlgebraic105
namespace AlgebraicDistance105
open BigOperators Filter Polynomial
noncomputable section
abbrev Bivar := Polynomial (Polynomial ℝ)
def mons (P : Bivar) := P.support.biUnion (fun i => (P.coeff i).support.image (Prod.mk i))
def coeff (P : Bivar) (p : ℕ × ℕ) := (P.coeff p.1).coeff p.2
def eval (P : Bivar) (x y : ℝ) := (P.eval (C x)).eval y

theorem support (P : Bivar) (p : ℕ × ℕ) : p∈mons P ↔ coeff P p≠0 := by
  obtain ⟨i,j⟩ := p
  simp [mons,coeff,Polynomial.mem_support_iff]
  exact fun h hn => h (by simp [hn])

theorem expanded (P : Bivar) (x y : ℝ) : eval P x y=∑ p∈mons P,coeff P p*(x^p.1*y^p.2) := by
  have dis : ∀ i∈P.support,∀ j∈P.support,i≠j →
    Disjoint ((P.coeff i).support.image (Prod.mk i)) ((P.coeff j).support.image (Prod.mk j)) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro v hv ht
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c,_,e⟩ := Finset.mem_image.mp ht
    exact ne (congrArg Prod.fst e).symm
  rw [mons,Finset.sum_biUnion dis,eval,Polynomial.eval_eq_sum (p:=P),Polynomial.sum_def,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  have inj : Function.Injective (Prod.mk i : ℕ → ℕ × ℕ) := fun _ _ h => congrArg Prod.snd h
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,coeff]
  rw [Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem nonzero_support (P : Bivar) (hp : P≠0) : (mons P).Nonempty := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show P.support≠∅ by simpa using hp)
  have c := Polynomial.mem_support_iff.mp hi
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr (show (P.coeff i).support≠∅ by simpa using c)
  exact ⟨(i,j),(support _ _).2 (Polynomial.mem_support_iff.mp hj)⟩

theorem transformed (P : Bivar) (hP : P≠0) (ρ : ℝ) (hρ : ρ≠0) :
    P.comp (C (C ρ)*(1-X))≠0 := by
  intro h
  let b : Bivar := 1-C (C ρ⁻¹)*X
  have eq : (C (C ρ)*(1-X)).comp b=X := by
    simp only [b,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.sub_comp,Polynomial.one_comp,Polynomial.X_comp]
    rw [sub_sub_cancel,←mul_assoc,←Polynomial.C_mul,←Polynomial.C_mul,mul_inv_cancel hρ]
    simp
  have bad := congrArg (fun q : Bivar => q.comp b) h
  simp only [Polynomial.comp_assoc,eq,Polynomial.comp_X,Polynomial.zero_comp] at bad
  exact hP bad

theorem transcendental (Cseq : ℕ → ℝ) (ρ A : ℝ) (hρ : 0<ρ) (hA : 0<A)
    (non : ∀ n,0≤Cseq n) (oz : Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*Cseq n)) atTop (nhds A))
    (P : Bivar) (hP : P≠0) :
    ¬∀ x : ℝ,0<x → x<ρ → eval P x (Radial105.value Cseq x)=0 := by
  let a := fun n => ρ^n*Cseq n
  let y := fun t => Radial105.value a (Radial105.ray t)
  let Q := P.comp (C (C ρ)*(1-X))
  have grow := Radial105.growth a (fun i => mul_nonneg (pow_nonneg hρ.le _) (non i)) A hA oz
  have invalid := LogAlgebraic105.rules_out (mons Q) (nonzero_support Q (transformed P hP ρ hρ.ne'))
    (coeff Q) (fun p hp => (support Q p).1 hp) y grow.1 grow.2
  intro eq
  apply invalid
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [←expanded]
  have same : y t=Radial105.value Cseq (ρ*Radial105.ray t) := by
    apply tsum_congr
    intro n
    simp only [a,mul_pow]; ring
  have range := Radial105.ray_range ht
  have bad := eq (ρ*Radial105.ray t) (mul_pos hρ range.1) (by nlinarith only [mul_lt_mul_of_pos_left range.2 hρ])
  rw [same]
  simpa [eval,Q,Radial105.ray,Polynomial.eval_comp,Polynomial.C_sub] using bad

end
end AlgebraicDistance105
#print axioms AlgebraicDistance105.transcendental



