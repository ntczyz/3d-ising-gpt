import Words160
/-! With unequal weights, extracting an active edge may insert a spin character. -/
open Finset Tile148
open scoped BigOperators Classical
noncomputable section
namespace Words160Asym

def ratio (f g : ℝ) := min f g / max f g
def source (f g a : ℝ) := if f<g then a else 1

theorem scalar (x a f g : ℝ) (x2 : x*x=1) :
    (1+f*x)*(1+g*x*a)=(1+f*g*a)+x*(f+g*a) := by
  have e : f*g*a*(x*x)=f*g*a := by rw [x2,mul_one]
  linarith only [e]

theorem active (f g a : ℝ) (a2 : a*a=1) :
    f+g*a = source f g a*(max f g+min f g*a) := by
  by_cases e : f<g
  · rw [source,if_pos e,max_eq_right e.le,min_eq_left e.le]
    have m : f*(a*a)=f := by rw [a2,mul_one]
    linarith only [m]
  · rw [source,if_neg e,max_eq_left (le_of_not_gt e),min_eq_right (le_of_not_gt e),one_mul]

theorem zeros {f g : ℝ} (hf : 0≤f) (hg : 0≤g) :
    max f g=0 ↔ f=0 ∧ g=0 := by
  constructor
  · intro e
    exact ⟨le_antisymm ((le_max_left _ _).trans e.le) hf,
      le_antisymm ((le_max_right _ _).trans e.le) hg⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem zero_active (a : ℝ) :
    ratio 0 0=0 ∧ source 0 0 a=1 ∧ (0:ℝ)+0*a=0 := by simp [ratio,source]

theorem range {f g : ℝ} (hf : 0≤f) (hg : 0≤g) :
    0≤ratio f g ∧ ratio f g≤1 := by
  have n := hf.trans (le_max_left f g)
  rcases n.eq_or_lt with z|z
  · obtain ⟨rfl,rfl⟩ := (zeros hf hg).mp z.symm
    simp [ratio]
  exact ⟨div_nonneg (le_min hf hg) z.le,(div_le_one z).mpr min_le_max⟩

theorem all_ranges {f g : ℝ} (hf : f∈Set.Icc (0:ℝ) 1) (hg : g∈Set.Icc (0:ℝ) 1) :
    max f g ∈ Set.Icc (0:ℝ) 1 ∧ ratio f g ∈ Set.Icc (0:ℝ) 1 ∧
      f*g ∈ Set.Icc (0:ℝ) 1 :=
  ⟨⟨hf.1.trans (le_max_left _ _),max_le hf.2 hg.2⟩,range hf.1 hg.1,
    mul_nonneg hf.1 hg.1,(mul_le_of_le_one_right hf.1 hg.2).trans hf.2⟩

theorem normalized {f g : ℝ} (hf : 0≤f) (hg : 0≤g) (a : ℝ) (a2 : a*a=1) :
    f+g*a=max f g * (1+ratio f g*a)*source f g a := by
  by_cases e : max f g=0
  · obtain ⟨rfl,rfl⟩ := (zeros hf hg).mp e
    simp
  rw [active f g a a2,ratio,mul_add (max f g),mul_one,←mul_assoc (max f g),mul_div_cancel₀ _ e,mul_comm]

theorem equal_weight {t : ℝ} (p : 0<t) :
    ratio t t=1 ∧ ∀ a, source t t a=1 := by simp [ratio,source,p.ne']

theorem spin_unit (b : Bool) : spin b*spin b=1 := by cases b <;> norm_num [spin]

theorem equality (x y : Bool) :
    (1+spin x*spin y)/2=if x=y then 1 else 0 := by
  cases x <;> cases y <;> norm_num [spin]

variable {I L : Type*}

def edgeSpin (E : L → I × I) (A : Config I) (e : L) :=
  spin (A (E e).1)*spin (A (E e).2)

theorem edge_unit (E : L → I × I) (A : Config I) (e : L) :
    edgeSpin E A e*edgeSpin E A e=1 := by
  rw [edgeSpin,mul_mul_mul_comm,spin_unit,spin_unit,mul_one]

theorem active_product (S : Finset L) (E : L → I × I) (A : Config I)
    (f g : L → ℝ) (hf : ∀ e∈S,0≤f e) (hg : ∀ e∈S,0≤g e) :
    (∏ e∈S,(f e+g e*edgeSpin E A e)) =
      (∏ e∈S,max (f e) (g e)) *
      (∏ e∈S,(1+ratio (f e) (g e)*edgeSpin E A e)) *
      (∏ e∈S.filter (fun k => f k<g k),edgeSpin E A e) := by
  rw [prod_filter,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl (fun e h => normalized (hf e h) (hg e h) _ (edge_unit E A e))

theorem hard_product (S : Finset L) (E : L → I × I) (A : Config I) :
    (∏ e∈S,(1+edgeSpin E A e)/2) =
      if Words160.agrees E S A then (1:ℝ) else 0 := by
  simp only [edgeSpin,equality]
  by_cases p : Words160.agrees E S A
  · rw [if_pos p]
    exact prod_eq_one (fun e h => if_pos (p e h))
  · rw [if_neg p]
    unfold Words160.agrees at p
    push_neg at p
    obtain ⟨e,h,d⟩ := p
    exact prod_eq_zero h (if_neg d)

#print axioms scalar
#print axioms active
#print axioms zero_active
#print axioms all_ranges
#print axioms normalized
#print axioms active_product
#print axioms hard_product
end Words160Asym
