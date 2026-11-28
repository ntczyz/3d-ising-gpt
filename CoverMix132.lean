import CoverUpdate132
namespace CoverMix132
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]

def applyKernel (P : S → S → ℝ) (f : S → ℝ) (y : S) := ∑ x,f x*P x y
def dist₁ (f g : S → ℝ) := ∑ x,|f x-g x|

theorem step_sum (P : S → S → ℝ) (row : ∀ x,∑ y,P x y=1) (f : S → ℝ) :
    (∑ y,applyKernel P f y)=∑ x,f x := by
  unfold applyKernel
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,row,mul_one]

theorem contraction (P : S → S → ℝ) (pos : ∀ x y,0≤P x y) (row : ∀ x,∑ y,P x y=1)
    (z : S) (δ : ℝ) (reset : ∀ x,δ≤P x z) (f g : S → ℝ) (same : ∑ x,f x=∑ x,g x) :
    dist₁ (applyKernel P f) (applyKernel P g)≤(1-δ)*dist₁ f g := by
  let c:=fun y : S => if y=z then δ else 0
  let Q:=fun x y => P x y-c y
  have nonneg (x y : S) : 0≤Q x y := by
    by_cases h : y=z
    · subst y; simpa [Q,c] using reset x
    · simpa [Q,c,h] using pos x y
  have rowQ (x : S) : ∑ y,Q x y=1-δ := by simp [Q,c,Finset.sum_sub_distrib,row]
  have fzero : (∑ x,(f x-g x))=0 := by rw [Finset.sum_sub_distrib,same,sub_self]
  have atY (y : S) : applyKernel P f y-applyKernel P g y=∑ x,(f x-g x)*Q x y := by
    simp only [Q,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,fzero,zero_mul,sub_zero,
      sub_mul,applyKernel]
    rw [same,sub_self,sub_zero]
  unfold dist₁
  simp_rw [atY]
  calc
    _ ≤ ∑ y,∑ x,|(f x-g x)*Q x y| :=
      Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ = (1-δ)*∑ x,|f x-g x| := by
      rw [Finset.sum_comm]
      simp only [abs_mul,abs_of_nonneg (nonneg _ _),←Finset.mul_sum,rowQ,←Finset.sum_mul,mul_comm]

def run (P : S → S → ℝ) (f : S → ℝ) : ℕ → S → ℝ
  | 0 => f
  | n+1 => applyKernel P (run P f n)

theorem run_sum (P : S → S → ℝ) (row : ∀ x,∑ y,P x y=1) (f : S → ℝ) (n : ℕ) :
    (∑ x,run P f n x)=∑ x,f x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (step_sum P row _).trans ih

theorem iterated (P : S → S → ℝ) (pos : ∀ x y,0≤P x y) (row : ∀ x,∑ y,P x y=1)
    (z : S) (δ : ℝ) (reset : ∀ x,δ≤P x z) (cap : δ≤1) (f g : S → ℝ)
    (same : ∑ x,f x=∑ x,g x) (stable : applyKernel P g=g) (n : ℕ) :
    dist₁ (run P f n) g≤(1-δ)^n*dist₁ f g := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have h:=contraction P pos row z δ reset (run P f n) g ((run_sum P row f n).trans same)
    rw [stable] at h
    exact h.trans ((mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr cap)).trans_eq (by ring))

open CoverChain132 CoverUpdate132
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def law (a b : I → V) (w : ℝ) (E : Finset I) (A : State E) :=
  weight a b w A / (∑ B : State E,weight a b w B)

theorem total (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (E : Finset I) :
    0 < ∑ B : State E,weight a b w B :=
  Finset.sum_pos (fun B _ => weight_pos a b w hw lt B) ⟨empty E,Finset.mem_univ _⟩

theorem law_sum (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (E : Finset I) :
    ∑ A : State E,law a b w E A=1 := by
  simp only [law,←Finset.sum_div,div_self (total a b w hw lt E).ne']

theorem stationary (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (E : Finset I) :
    applyKernel (transition (E:=E) a b w) (law a b w E)=law a b w E := by
  funext B
  unfold applyKernel law
  simp_rw [div_mul_eq_mul_div,←Finset.sum_div,fixed a b w hw lt]

theorem approximation (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (E : Finset I)
    (μ : State E → ℝ) (prob : ∑ A,μ A=1) (n : ℕ) :
    dist₁ (run (transition a b w) μ n) (law a b w E)≤
      (1-(w^2)^E.card)^n*dist₁ μ (law a b w E) :=
  iterated (transition a b w) (nonnegative a b w hw lt) (stochastic a b w hw lt) (empty E) _
    (reset a b w hw lt) (pow_le_one _ (sq_nonneg _) (by
      nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1+w by positivity)]))
    μ _ (prob.trans (law_sum _ _ _ hw lt E).symm) (stationary _ _ _ hw lt E) n

/-- The normalized signed law is uniquely determined by spin-free inclusion/vacancy equations. -/
theorem unique (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (E : Finset I)
    (μ : State E → ℝ) (normal : ∑ A,μ A=1)
    (eqs : ∀ M : State E,(∑ B : State E,if M.val⊆B.val then μ B else 0)=
      ((1-w^2)^M.val.card/CoverDuality132.scale a b (Thinning132.footprint a b M.val) E w)*
      ∑ A : State E,if CoverDuality132.void a b (Thinning132.footprint a b M.val) A.val then μ A else 0) :
    μ=law a b w E := by
  have fixμ : applyKernel (transition a b w) μ=μ := (fixed_iff a b w hw lt μ).mpr eqs
  have h:=approximation a b w hw lt E μ normal 1
  rw [run,run,fixμ,pow_one] at h
  have pos : 0<(w^2)^E.card := by positivity
  have non : 0≤dist₁ μ (law a b w E) := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have zero : dist₁ μ (law a b w E)=0 := by
    by_contra bad
    have strict:=mul_pos pos (lt_of_le_of_ne non (Ne.symm bad))
    nlinarith only [strict,h]
  funext A
  have le:=Finset.single_le_sum (f:=fun B => |μ B-law a b w E B|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ A)
  change _≤dist₁ μ (law a b w E) at le
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (zero ▸ le) (abs_nonneg _)))

#print axioms approximation
#print axioms unique
end
end CoverMix132
