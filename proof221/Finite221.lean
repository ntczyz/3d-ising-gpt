import Cover221
set_option autoImplicit false
namespace Interval221
open Set

noncomputable def run (c w : ℝ) : List ℝ → ℝ
  | [] => w
  | a::as => advance c a (run c w as)

theorem forward (c : ℝ) (p : 0<c) (q : c≤1/2) (z : List ℝ) (w : ℝ)
    (x : w∈Icc (0:ℝ) 1) (a : ∀i∈z,i∈Icc (0:ℝ) (1/2)) :
    run c w z ∈ Icc (0:ℝ) 1 := by
  induction z with
  | nil => exact x
  | cons b bs ih =>
    exact onUnit _ _ _ p.le q (a _ (List.mem_cons_self _ _))
      (ih (fun i k=>a i (List.mem_cons_of_mem _ k)))

def rangeData (S : ℝ→Prop) (c : ℝ) :=
  ∃L U:ℝ,0≤L ∧ L<U ∧ U≤1 ∧ ∀n:ℕ,∀x∈Icc L U,
    ∃z:List ℝ,z.length=n ∧ (∀i∈z,S i ∧ i∈Icc (0:ℝ) (1/2)) ∧
       ∀w∈Icc (0:ℝ) 1, |run c w z-x|≤c^n

theorem realiseRange (S : ℝ→Prop) (c : ℝ) (p : 0<c) (q : c≤1/2) (h : fine S c) :
    rangeData S c := by
  obtain ⟨L,U,a,b,d,k⟩ := back p q h
  refine ⟨L,U,a,b,d,?_⟩
  intro n
  induction n with
  | zero =>
    intro x u
    refine ⟨[],rfl,by simp,?_⟩
    intro w j
    rw [run,pow_zero,abs_le]
    exact ⟨by linarith [u.2,j.1],by linarith [u.1,j.2]⟩
  | succ n ih =>
    intro x u
    obtain ⟨f,e,ef,y,j,rfl⟩ := k x u
    obtain ⟨z,l,v,hz⟩ := ih y j
    refine ⟨f::z,by simp [l],?_,?_⟩
    · intro i g
      rcases List.mem_cons.mp g with rfl|g
      · exact ⟨e,ef⟩
      · exact v i g
    intro w hw
    have g := forward c p q z w hw (fun i r=>(v i r).2)
    have vv : y∈Icc (0:ℝ) 1 := ⟨le_trans a j.1,le_trans j.2 d⟩
    rw [run,pow_succ']
    exact le_trans (shrink c f _ _ p.le q ef g vv)
      (mul_le_mul_of_nonneg_left (hz w hw) p.le)

theorem chooseAll (S : ℝ→Prop) (c : ℝ) (p : 0<c) (q : c≤1/2) (h : loose S 1) :
    ∃N:ℕ,∀l:List ℝ,N≤l.length → (∀r∈l,0<r∧r≤1/10) →
    ∀ (r z : ℝ), (0 < r) → (r ≤ 1/5) → (0 ≤ z) → (z ≤ 1/5) →
    rangeData (addRoot (grown S l) r z) c := by
  obtain ⟨N,e⟩ := finalBank _ _ p h
  exact ⟨N,fun l w g r z a b d k=>realiseRange _ _ p q (e l w g r z a b d k)⟩

#print axioms forward
#print axioms realiseRange
#print axioms chooseAll
end Interval221
