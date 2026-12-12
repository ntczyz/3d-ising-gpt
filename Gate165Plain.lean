import Gate165Wick
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
variable {I : Type} [Fintype I] [LinearOrder I]

def bond (a b : I) (t : ℝ) (f : Tensor I) (x : State I) :=
  f x+t*f (jump a b x)

def quiet (s : Finset I) (f : Tensor I) := ∀ x,f x ≠ 0 → ∀ i ∈ s,x i=false

theorem quiet_vacuum (s : Finset I) : quiet s (vacuum I) := by
  intro x h i _
  simp only [vacuum] at h
  split at h
  · rename_i q; exact q i
  · exact (h rfl).elim

theorem reduce_gate {a b : I} (t : ℝ) {f : Tensor I} (q : quiet (mid a b) f) :
    bond a b t f=gate a b false t f := by
  funext x
  by_cases u : f (jump a b x)=0
  · simp [gate,bond,change,u]
  have h : mark a b false x=1 := by
    apply prod_eq_one
    intro i m
    have f₁ : i ∈ mid a b := m
    have w := (mem_filter.mp f₁).2
    have z := q _ u i f₁
    simp only [jump,turn,if_neg w.1.ne',if_neg w.2.ne] at z
    rw [z];rfl
  simp only [bond,gate,change,h,one_mul]

theorem free_pair {a b : I} (t : ℝ) (h : a<b) {f : Tensor I}
    (v : matchgate f) (q : quiet (mid a b) f) : matchgate (bond a b t f) := by
  rw [reduce_gate t q]
  exact preserve v h false t

theorem adjacent {a b : I} (t : ℝ) (h : a<b) (g : ∀ i : I,a<i → i<b → False)
    {f : Tensor I} (v : matchgate f) : matchgate (bond a b t f) := by
  refine free_pair t h v ?_
  intro x _ i j
  exact (g i (mem_filter.mp j).2.1 (mem_filter.mp j).2.2).elim

theorem inner_quiet {a b r s : I} {t : ℝ} {f : Tensor I}
    (q : quiet (mid a b) f) (u : a<r) (v : s<b) : quiet (mid r s) (bond a b t f) := by
  intro x h i m
  have k := (mem_filter.mp m).2
  have l := u.trans k.1
  have p := k.2.trans v
  have j : i∈mid a b := mem_filter.mpr ⟨mem_univ _,l,p⟩
  by_cases z : f x=0
  · have w : f (jump a b x)≠0 := fun g => h (by simp [bond,g,z])
    simpa only [jump,turn,if_neg l.ne',if_neg p.ne] using q _ w i j
  · exact q _ z i j

theorem jump_sign (s : Finset I) (a b : I) (x : State I) :
    sign s (jump a b x)=
    if a∈s then (if b∈s then sign s x else -sign s x)
    else (if b∈s then -sign s x else sign s x) := by
  by_cases l : a∈s <;> by_cases r : b∈s <;> simp [jump,sign_turn,l,r]

def balanced (s u : Finset I) (f : Tensor I) := ∀ x,f x≠0 → sign s x=sign u x

theorem vac_balanced (s u : Finset I) : balanced s u (vacuum I) := by
  intro x h
  have g := quiet_vacuum univ x h
  have w : x=nilState I := funext (fun i => g i (mem_univ _))
  rw [w,sign_nil,sign_nil]

theorem bond_balanced {s u : Finset I} {a b : I}
    (g : (a∈s ↔ a∉u) ∧ (b∈s ↔ b∉u)) {t : ℝ} {f : Tensor I} (h : balanced s u f) :
    balanced s u (bond a b t f) := by
  intro x p
  by_cases z : f x=0
  · have w : f (jump a b x)≠0 := fun m => p (by simp [bond,m,z])
    have k := h _ w
    rw [jump_sign,jump_sign] at k
    by_cases l : a∈u <;> by_cases r : b∈u <;> simpa [g.1,g.2,l,r] using k
  · exact h _ z

#print axioms free_pair
#print axioms bond_balanced
end Gate165
