import BranchSeries105
namespace DelayThermal105
open BigOperators
noncomputable section
variable {S I : Type*}
structure Rules (S I : Type*) where
  branches : S → Finset I
  child : S → I → S
  weight : S → I → ℝ
  wait : S → I → ℕ
  base : S → ℝ
  bounded : ∀ s,|base s|≤1
namespace Rules
variable (g : Rules S I)
def normBudget (r : ℝ) := ∀ s,∑ i∈g.branches s,|g.weight s i*r^(g.wait s i+1)|≤1
def unfoldSystem (r : ℝ) (b : g.normBudget r) : BranchSeries105.System (S×ℕ) (Option I) where
  branches := fun ⟨s,k⟩ => match k with
    | 0 => (g.branches s).map Function.Embedding.some
    | _+1 => {none}
  child := fun ⟨s,k⟩ i => match k,i with
    | 0,some j => (g.child s j,g.wait s j)
    | _ ,_ => (s,k-1)
  weight := fun ⟨s,k⟩ i => match k,i with
    | 0,some j => g.weight s j*r^(g.wait s j+1)
    | _,_ => 1
  base := fun ⟨s,k⟩ => if k=0 then g.base s else 0
  bounded := by rintro ⟨s,k⟩; cases k <;> simp [g.bounded]
  budget := by rintro ⟨s,k⟩; cases k <;> simp [b s]

def tilted (f : S → ℝ) (z : ℝ) (sk : S×ℕ) := z^sk.2*f sk.1
theorem solves (r z : ℝ) (b : g.normBudget r) (f : S → ℝ)
    (h : ∀ s,f s=g.base s+∑ i∈g.branches s,g.weight s i*(r*z)^(g.wait s i+1)*f (g.child s i)) :
    ∀ sk,tilted f z sk=(g.unfoldSystem r b).base sk+
      z*(g.unfoldSystem r b).step (tilted f z) sk := by
  rintro ⟨s,k⟩
  cases k with
  | zero =>
    simp only [tilted,unfoldSystem,BranchSeries105.System.step,pow_zero,one_mul,if_pos,
      Finset.sum_map,Function.Embedding.some_apply,Finset.mul_sum]
    rw [h s]
    apply congrArg₂ (·+·) rfl
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,pow_succ z]; ring
  | succ k =>
    simp [tilted,unfoldSystem,BranchSeries105.System.step,pow_succ]
    ring
theorem identify (r z : ℝ) (b : g.normBudget r) (hz : |z|<1) (f : S → ℝ)
    (bounded : ∀ s,|f s|≤1)
    (h : ∀ s,f s=g.base s+∑ i∈g.branches s,g.weight s i*(r*z)^(g.wait s i+1)*f (g.child s i))
    (s : S) : f s=((g.unfoldSystem r b).series (s,0)).sum z := by
  have bb (sk : S×ℕ) : |tilted f z sk|≤1 := by
    rw [tilted,abs_mul,abs_pow]
    exact mul_le_one (pow_le_one _ (abs_nonneg _) hz.le) (abs_nonneg _) (bounded _)
  simpa [tilted] using (g.unfoldSystem r b).identifies (tilted f z) z hz bb (g.solves r z b f h) (s,0)
end Rules
end
end DelayThermal105
#print axioms DelayThermal105.Rules.identify

