import BondIter132
namespace MaskBracket132
open CoveredSources132 CoverChain132 CoverMask132 CoverRecurrence132 FiniteLocal132 BondIter132
open CoverMix132 (law)
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
abbrev ordered {E : Finset I} (A B : State E) := A.val⊆B.val
def increasing {E : Finset I} (f : State E → ℝ) := ∀ A B,ordered A B → f A≤f B
def decreasing {E : Finset I} (f : State E → ℝ) := ∀ A B,ordered A B → f B≤f A

theorem prune_reverses (a b : I → V) {E : Finset I} {A B : State E} (h : ordered A B) (M : State E) :
    ordered (prune a b B M) (prune a b A M) := by
  have sub : Thinning132.footprint a b A.val⊆Thinning132.footprint a b B.val :=
    Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)
  intro e he
  obtain ⟨mem,p,q⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨mem,fun x => p (sub x),fun x => q (sub x)⟩

theorem reverse_inc (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    {f : State E → ℝ} (hi : increasing f) : decreasing (expected a b w f) := by
  intro A B h
  exact Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hi _ _ (prune_reverses a b h M))
    (nonnegative a b w hw lt (empty E) M))
theorem reverse_dec (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    {f : State E → ℝ} (hi : decreasing f) : increasing (expected a b w f) := by
  intro A B h
  exact Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hi _ _ (prune_reverses a b h M))
    (nonnegative a b w hw lt (empty E) M))

theorem directions (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    {f : State E → ℝ} (hi : increasing f) (n : ℕ) :
    increasing (observable a b w (2*n) f) ∧ decreasing (observable a b w (2*n+1) f) := by
  induction n with
  | zero => exact ⟨hi,reverse_inc a b w hw lt hi⟩
  | succ n ih =>
    have up:=reverse_dec a b w hw lt ih.2
    have dn:=reverse_inc a b w hw lt up
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simpa only [observable,Function.iterate_succ_apply'] using And.intro up dn

theorem mass_one (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (E : Finset I) :
    ∑ M : State E,mask a b w E M=1 := stochastic a b w hw lt (empty E)

theorem range_step (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    {f : State E → ℝ} {l r : ℝ} (lo : ∀ A,l≤f A) (hi : ∀ A,f A≤r) (A : State E) :
    l≤expected a b w f A ∧ expected a b w f A≤r := by
  have base (t : ℝ) : (∑ M : State E,mask a b w E M*t)=t := by rw [←Finset.sum_mul,mass_one a b w hw lt,one_mul]
  constructor
  · rw [←base l]; exact Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (lo _) (nonnegative a b w hw lt _ M))
  · rw [←base r]; exact Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hi _) (nonnegative a b w hw lt _ M))

theorem between (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    {f : State E → ℝ} (hi : increasing f) (n : ℕ) :
    observable a b w (2*n) f (empty E) ≤ ∑ A : State E,law a b w E A*f A ∧
    (∑ A : State E,law a b w E A*f A) ≤ observable a b w (2*n+1) f (empty E) := by
  obtain ⟨up,dn⟩:=directions a b w hw lt hi n
  have pos (B : State E) := (div_nonneg (weight_pos a b w hw lt B).le (CoverMix132.total a b w hw lt E).le)
  have norm (t : ℝ) : (∑ A : State E,law a b w E A*t)=t := by rw [←Finset.sum_mul,CoverMix132.law_sum a b w hw lt E,one_mul]
  constructor
  · rw [←average a b w hw lt f (2*n),←norm (observable a b w (2*n) f (empty E))]
    exact Finset.sum_le_sum (fun A _ => mul_le_mul_of_nonneg_left (up _ _ (Finset.empty_subset _)) (pos A))
  · rw [←average a b w hw lt f (2*n+1),←norm (observable a b w (2*n+1) f (empty E))]
    exact Finset.sum_le_sum (fun A _ => mul_le_mul_of_nonneg_left (dn _ _ (Finset.empty_subset _)) (pos A))

theorem nested (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    {f : State E → ℝ} (hi : increasing f) (n : ℕ) :
    observable a b w (2*n) f (empty E)≤observable a b w (2*(n+1)) f (empty E) ∧
    observable a b w (2*(n+1)+1) f (empty E)≤observable a b w (2*n+1) f (empty E) := by
  obtain ⟨up,dn⟩:=directions a b w hw lt hi n
  let lo:=observable a b w (2*n) f (empty E)
  let top:=observable a b w (2*n+1) f (empty E)
  have norm (t : ℝ) : (∑ M : State E,mask a b w E M*t)=t := by rw [←Finset.sum_mul,mass_one a b w hw lt,one_mul]
  have loStep {g : State E → ℝ} (bound : ∀ A,lo≤g A) (A : State E) : lo≤expected a b w g A := by
    rw [←norm lo]; exact Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (bound _) (nonnegative a b w hw lt _ M))
  have hiStep {g : State E → ℝ} (bound : ∀ A,g A≤top) (A : State E) : expected a b w g A≤top := by
    rw [←norm top]; exact Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (bound _) (nonnegative a b w hw lt _ M))
  have l:=loStep (loStep (fun A => up (empty E) A (Finset.empty_subset _))) (empty E)
  have r:=hiStep (hiStep (fun A => dn (empty E) A (Finset.empty_subset _))) (empty E)
  rw [show 2*(n+1)=2*n+1+1 by omega,show 2*n+1+1+1=(2*n+1)+1+1 by omega]
  exact ⟨by simpa only [observable,Function.iterate_succ_apply'] using l,
    by simpa only [top,observable,Function.iterate_succ_apply'] using r⟩

theorem increasing_event {E : Finset I} (B : Finset I) : increasing (event (E:=E) B) := by
  intro x y h
  by_cases s : B⊆x.val
  · simp [event,s,s.trans h]
  · by_cases t : B⊆y.val <;> simp [event,s,t]

theorem finite_brackets (a b : I → V) (E : Finset I) (K : ℝ) (hk : 0<K) {e : I}
    (he : e∈E) (distinct : a e≠b e) (n : ℕ) :
    let w:=Real.exp (-2*K)
    (4/(1-w^2)*value a b E w (2*n) {e}-1≤GibbsMono105.corr E a b K (GraphSources105.ends (a e) (b e))) ∧
    (GibbsMono105.corr E a b K (GraphSources105.ends (a e) (b e))≤4/(1-w^2)*value a b E w (2*n+1) {e}-1) := by
  let w:=Real.exp (-2*K)
  have hw : 0<w:=Real.exp_pos _
  have lt : w<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h:=between a b w hw lt (increasing_event (E:=E) {e}) n
  have s : event (E:=E) {e}=LocalMask132.occupied e := by funext A; simp [event,LocalMask132.occupied]
  have ee (n : ℕ) := BondIter132.exact a b w hw lt n (Finset.singleton_subset_iff.mpr he)
  rw [←ee (2*n),←ee (2*n+1)] at h
  simp only [s,occupation,edge_correlation a b E he distinct K] at h
  have p : 0<1-w^2 := by nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1+w by positivity)]
  let C:=GibbsMono105.corr E a b K (GraphSources105.ends (a e) (b e))
  change value a b E w (2*n) {e}≤(1-w^2)*(1+C)/4 ∧ (1-w^2)*(1+C)/4≤value a b E w (2*n+1) {e} at h
  change 4/(1-w^2)*_-1≤C ∧ C≤4/(1-w^2)*_-1
  constructor
  · apply (sub_le_iff_le_add).mpr
    rw [div_mul_eq_mul_div,div_le_iff p]
    linarith only [h.1]
  · apply (le_sub_iff_add_le).mpr
    rw [div_mul_eq_mul_div,le_div_iff p]
    linarith only [h.2]

#print axioms finite_brackets
#print axioms nested
end
end MaskBracket132
