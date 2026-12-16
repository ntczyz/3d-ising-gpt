import Reduce194
/-! A uniform bound for the span after finitely many bounded-degree algebraic
operations on a fixed number of arbitrary inputs. No assumption on the
ambient extension degree. -/
namespace Tower194
open Grade194 Reduce194 Finset
open Submodule (span subset_span)
open scoped BigOperators
noncomputable section
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

def budget (V : Submodule F E) (r : ℕ) : Prop :=
  ∃ a : E, a≠0 ∧ ∃ s : Finset E, s.card≤r ∧ ∀ b∈V, a*b ∈ span F (s:Set E)

theorem increase {V : Submodule F E} {r r' : ℕ} (h : budget V r) (le : r≤r') : budget V r' := by
  obtain ⟨a,ha,s,hs,H⟩ := h
  exact ⟨a,ha,s,hs.trans le,H⟩

theorem via {V W : Submodule F E} {r : ℕ} {u : E} (hu : u≠0)
    (lifted : ∀ b∈V, u*b ∈ W) (h : budget W r) : budget V r := by
  obtain ⟨a,ha,s,hs,H⟩ := h
  refine ⟨a*u,mul_ne_zero ha hu,s,hs,fun b hb => ?_⟩
  rw [mul_assoc]
  exact H _ (lifted b hb)

theorem extend (A : Grade F E) (y : E) (n e r : ℕ)
    (h : budget (A.atN n) r) : budget (rows A y n e) (r*e) := by
  classical
  obtain ⟨a,ha,s,hs,H⟩ := h
  let f : E × ℕ → E := fun p => p.1*y^p.2
  let t := (s ×ˢ range e).image f
  refine ⟨a,ha,t,?_,?_⟩
  · exact card_image_le.trans (by rw [card_product,card_range];exact Nat.mul_le_mul_right e hs)
  intro v hv
  apply left_span hv
  rintro _ ⟨b,hb,i,hi,rfl⟩
  rw [←mul_assoc,mul_comm]
  apply left_span (H b hb)
  intro c hc
  rw [mul_comm]
  apply subset_span
  change c*y^i ∈ t
  exact mem_image.mpr ⟨(c,i),mem_product.mpr ⟨hc,mem_range.mpr hi⟩,rfl⟩

theorem free_inputs (F : Type*) [Field F] [Algebra F E] (xs : List E) (n : ℕ) :
    budget ((base F xs).atN n) ((n+1)^xs.length) := by
  classical
  induction xs with
  | nil =>
    refine ⟨1,one_ne_zero,{1},by simp,fun b hb => ?_⟩
    simpa [base,ground] using hb
  | cons x xs ih =>
    rw [base,List.length_cons,pow_succ]
    exact extend _ _ _ _ _ ih

inductive Circuit (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (xs : List E) (D : ℕ) : ℕ → Grade F E → Prop
  | start : Circuit F xs D 0 (base F xs)
  | step {n : ℕ} {A : Grade F E} {y : E} :
      Circuit F xs D n A → Gate A y D → Circuit F xs D (n+1) (adjoin A y)

theorem growth {xs : List E} {D m : ℕ} {A : Grade F E} (H : Circuit F xs D m A)
    (n : ℕ) : budget (A.atN n) (( (D+1)^m*n+1)^xs.length * D^m) := by
  induction H generalizing n with
  | start => simpa using free_inputs F xs n
  | @step m B y _ g ih =>
    apply via (pow_ne_zero n g.ne) (fun b hb => reduce_all g n hb)
    have h := extend B y _ g.e _ (ih ((D+1)*n))
    apply increase h
    rw [pow_succ (D+1),pow_succ D,mul_assoc ((D+1)^m),←mul_assoc _ (D^m) D]
    exact Nat.mul_le_mul_left _ g.degree

#print axioms via
#print axioms extend
#print axioms free_inputs
#print axioms growth
end
end Tower194
