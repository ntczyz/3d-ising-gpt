import CoveredSources132

namespace CoverEvents132
open GraphSources105 CoveredSources132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def spinWeight (E : Finset I) (a b : I → V) (K : ℝ) (s : V → Bool) :=
  Real.exp (K*∑ e∈E,Incident102.sign (s (a e))*Incident102.sign (s (b e)))

def single (x v : V) : ℕ := if v=x then 1 else 0

theorem chi_single (x : V) (s : V → Bool) : chi (single x) s=Incident102.sign (s x) := by
  simp [chi,single,apply_ite]

def flip : (V → Bool) ≃ (V → Bool) where
  toFun s v := !(s v)
  invFun s v := !(s v)
  left_inv s := by funext v; simp
  right_inv s := by funext v; simp

theorem sign_flip (s : Bool) : Incident102.sign (!s) = -Incident102.sign s := by
  cases s <;> norm_num [Incident102.sign]

theorem flip_invariant (E : Finset I) (a b : I → V) (K : ℝ) (s : V → Bool) :
    spinWeight E a b K (flip s)=spinWeight E a b K s := by
  simp [spinWeight,flip,sign_flip]

theorem zero_single (E : Finset I) (a b : I → V) (K : ℝ) (x : V) :
    gibbs E a b K (single x)=0 := by
  let f := fun s : V → Bool => Incident102.sign (s x)*spinWeight E a b K s
  have odd (s : V → Bool) : f (flip s) = -f s := by
    dsimp only [f]; rw [flip_invariant]; change Incident102.sign (!(s x))*_=_
    rw [sign_flip,neg_mul]
  have h := (@flip V).sum_comp f
  simp_rw [odd,Finset.sum_neg_distrib] at h
  simp only [gibbs,chi_single]
  change ∑ s,f s=0
  linarith only [h]

theorem deg_split (E A : Finset I) (a b : I → V) (v : V) (sub : A⊆E) :
    deg a b A v+deg a b (E\A) v=deg a b E v := by
  unfold deg
  rw [←Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset sub]

def cond (w : ℝ) (t i j : ℕ) := site w t i j/site w 0 i j

theorem site_pos (w : ℝ) (hw : 0<w) (i j : ℕ) : 0<site w 0 i j := by
  unfold site
  split_ifs <;> simp only [pow_zero,one_mul] <;> positivity

theorem cond_zero (w : ℝ) (hw : 0<w) (i j : ℕ) : cond w 0 i j=1 :=
  div_self (site_pos w hw i j).ne'

theorem tilted (a b : I → V) (E A : Finset I) (w : ℝ) (hw : 0<w) (τ : V → ℕ) :
    term a b w τ E A = term a b w (fun _ => 0) E A*
      ∏ v,cond w (τ v) (deg a b A v) (deg a b (E\A) v) := by
  unfold term
  rw [mul_assoc,←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  unfold cond
  field_simp [(site_pos w hw _ _).ne']

def magnetic (a b : I → V) (E A : Finset I) (w : ℝ) (x : V) :=
  cond w 1 (deg a b A x) (deg a b (E\A) x)

theorem single_term (a b : I → V) (E A : Finset I) (w : ℝ) (hw : 0<w) (x : V) :
    term a b w (single x) E A=term a b w (fun _ => 0) E A*magnetic a b E A w x := by
  rw [tilted _ _ _ _ w hw]
  congr 1
  have atV (v : V) : cond w (single x v) (deg a b A v) (deg a b (E\A) v)=
      if v=x then magnetic a b E A w v else 1 := by
    by_cases eqn : v=x <;> simp [single,eqn,magnetic,cond_zero w hw]
  simp_rw [atV]
  simp

theorem pair_term (a b : I → V) (E A : Finset I) (w : ℝ) (hw : 0<w) {x y : V} (ne : x≠y) :
    term a b w (ends x y) E A=
      term a b w (fun _ => 0) E A*(magnetic a b E A w x*magnetic a b E A w y) := by
  rw [tilted _ _ _ _ w hw]
  congr 1
  have atV (v : V) :
      cond w (ends x y v) (deg a b A v) (deg a b (E\A) v)=
      (if v=x then magnetic a b E A w v else 1)*(if v=y then magnetic a b E A w v else 1) := by
    by_cases h : v=x
    · subst v; simp [ends,ne,magnetic]
    · by_cases g : v=y
      · subst v; simp [ends,h,magnetic]
      · simp [ends,h,g,cond_zero w hw]
  simp_rw [atV,Finset.prod_mul_distrib]
  simp

def vacant (a b : I → V) (A : Finset I) (x : V) : ℝ := if deg a b A x=0 then 1 else 0

theorem vacancy (a b : I → V) (E A : Finset I) (sub : A⊆E) (w : ℝ) (hw : 0<w) (x : V) :
    2*vacant a b A x=(1+w^deg a b E x)*(1+magnetic a b E A w x) := by
  have d := deg_split E A a b x sub
  by_cases h : deg a b A x=0
  · rw [h,zero_add] at d
    simp [vacant,h,magnetic,cond,site,d]
    field_simp [show w^deg a b E x+1≠0 by positivity]
    ring
  · simp [vacant,h,magnetic,cond,site,(pow_pos hw (deg a b (E\A) x)).ne']

def z (a b : I → V) (E : Finset I) (w : ℝ) := sumEdges E a b w (fun _ => 0)

def mean (a b : I → V) (E : Finset I) (w : ℝ) (f : Finset I → ℝ) :=
  (∑ A∈E.powerset,term a b w (fun _ => 0) E A*f A)/z a b E w

theorem positive_z (a b : I → V) (E : Finset I) (K : ℝ) :
    0<z a b E (Real.exp (-2*K)) := by
  have h := GibbsMono105.vacuum E a b K
  rw [transform] at h
  exact pos_of_mul_pos_right h (pow_pos (Real.exp_pos _) _).le

theorem zero_source (a b : I → V) (E : Finset I) (K : ℝ) (x : V) :
    sumEdges E a b (Real.exp (-2*K)) (single x)=0 := by
  have h := zero_single E a b K x
  rw [transform] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_pos (Real.exp_pos _) _).ne'

/-- Single-vertex vacancy in the selected-bond ensemble is known exactly at each temperature. -/
theorem one (a b : I → V) (E : Finset I) (K : ℝ) (x : V) :
    let w:=Real.exp (-2*K)
    mean a b E w (fun A => vacant a b A x)=(1+w^deg a b E x)/2 := by
  let w:=Real.exp (-2*K)
  have hw : 0<w := Real.exp_pos _
  let m := fun A => term a b w (fun _ => 0) E A
  have part (A : Finset I) (hA : A∈E.powerset) :
      m A*vacant a b A x=((1+w^deg a b E x)/2)*(m A+term a b w (single x) E A) := by
    rw [single_term a b E A w hw]
    have h := vacancy a b E A (Finset.mem_powerset.mp hA) w hw x
    change m A*_=_*(m A+m A*_)
    linear_combination (m A/2)*h
  dsimp only
  change (∑ A∈E.powerset,m A*vacant a b A x)/z a b E w=_
  rw [Finset.sum_congr rfl part,←Finset.mul_sum,Finset.sum_add_distrib]
  change (_*(z a b E w+sumEdges E a b w (single x)))/z a b E w=_
  rw [zero_source,add_zero,mul_div_cancel_right₀ _ (positive_z _ _ _ _).ne']

/-- All dependence between two distinct spins is retained by two vacancy indicators. -/
theorem two (a b : I → V) (E : Finset I) (K : ℝ) {x y : V} (ne : x≠y) :
    let w:=Real.exp (-2*K)
    mean a b E w (fun A => vacant a b A x*vacant a b A y)=
      ((1+w^deg a b E x)*(1+w^deg a b E y)/4)*(1+GibbsMono105.corr E a b K (ends x y)) := by
  let w:=Real.exp (-2*K)
  have hw : 0<w := Real.exp_pos _
  let m := fun A => term a b w (fun _ => 0) E A
  let c:=(1+w^deg a b E x)*(1+w^deg a b E y)/4
  have part (A : Finset I) (hA : A∈E.powerset) :
      m A*(vacant a b A x*vacant a b A y)=c*(m A+term a b w (single x) E A+
        term a b w (single y) E A+term a b w (ends x y) E A) := by
    rw [single_term a b E A w hw,single_term a b E A w hw,pair_term a b E A w hw ne]
    have hx := vacancy a b E A (Finset.mem_powerset.mp hA) w hw x
    have hy := vacancy a b E A (Finset.mem_powerset.mp hA) w hw y
    dsimp only [c,m]
    linear_combination (term a b w (fun _ => 0) E A*vacant a b A y/2)*hx +
      (term a b w (fun _ => 0) E A*(1+w^deg a b E x)*(1+magnetic a b E A w x)/4)*hy
  dsimp only
  change (∑ A∈E.powerset,m A*(vacant a b A x*vacant a b A y))/z a b E w=c*_
  rw [Finset.sum_congr rfl part,←Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  change c*(((z a b E w+sumEdges E a b w (single x))+sumEdges E a b w (single y))+
    sumEdges E a b w (ends x y))/z a b E w=_
  rw [zero_source,zero_source,add_zero,add_zero,ratio]
  change c*(z a b E w+sumEdges E a b w (ends x y))/z a b E w=
    c*(1+sumEdges E a b w (ends x y)/z a b E w)
  field_simp [(positive_z a b E K).ne']

#print axioms one
#print axioms two
end
end CoverEvents132
