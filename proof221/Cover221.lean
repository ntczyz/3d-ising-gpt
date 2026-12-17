import Maps221
set_option autoImplicit false
namespace Interval221
open Set
variable {S : ℝ→Prop} {a b c δ L U : ℝ}

theorem outputSpan (p : 0<c) (q : c≤1/2) (u : 0≤a) (v : a<b) (w : b≤1/2)
    (l : L∈Icc (0:ℝ) 1) (r : U∈Icc (0:ℝ) 1)
    (x : advance c a L=L) (y : advance c b U=U) : (b-a)/3 ≤ U-L := by
  have g : (b-a)/3≤advance c b L-advance c a L :=
    (step _ _ _ u v.le (by linarith) (mul_nonneg p.le l.1)
      (le_trans (mul_le_of_le_one_right p.le l.2) q)).1
  rw [x] at g
  have z := le_trans u v.le
  have j : L≤U := by
    by_contra h
    have b1 := le_trans (le_abs_self _) (shrink c b L U p.le q ⟨z,w⟩ l r)
    rw [y,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at b1
    linarith [mul_le_mul_of_nonneg_right q (sub_nonneg.mpr (le_of_not_ge h))]
  have n := monotoneStep _ _ _ _ p q z w l.1 j r.2
  rw [y] at n
  linarith [mul_nonneg p.le (sub_nonneg.mpr j)]

theorem overlap (p : 0<c) (q : c≤1/2) (u : 0≤a) (v : a≤b) (w : b≤1/2)
    (l : 0≤L) (j : L≤U) (h : U≤1) (s : b-a≤c*(U-L)/3) :
    advance c b L≤advance c a U := by
  have z := monotoneStep _ _ _ _ p q u (le_trans v w) l j h
  have g : advance c b L-advance c a L≤b-a :=
    (step _ _ _ u v (by linarith) (mul_nonneg p.le l)
      (le_trans (mul_le_of_le_one_right p.le (le_trans j h)) q)).2
  linarith

theorem cross (bound : Grid S δ a b) (p : 0<c) (q : c≤1/2) (u : 0≤a) (w : b≤1/2)
    (l : 0≤L) (j : L≤U) (h : U≤1) (s : δ≤c*(U-L)/3) :
    ∀x∈Icc (advance c a L) (advance c b U),
      ∃d,S d ∧ d∈Icc (0:ℝ) (1/2) ∧ ∃y∈Icc L U,advance c d y=x := by
  induction bound with
  | @step a b ha hb le g =>
    intro x hx
    by_cases z : x≤advance c a U
    · exact ⟨a,ha,⟨u,le_trans le w⟩,intermediate_value_Icc j
        (continuousStep _ _ _ _ p.le u l) ⟨hx.1,z⟩⟩
    · have e := overlap p q u le w l j h (le_trans g s)
      have b0 := le_trans u le
      exact ⟨b,hb,⟨b0,w⟩,intermediate_value_Icc j
        (continuousStep _ _ _ _ p.le b0 l) ⟨le_trans e (le_of_not_ge z),hx.2⟩⟩
  | @join a b z m n g i =>
    intro x hx
    have b0 := le_trans u m.ordered
    have b1 := le_trans n.ordered w
    by_cases e : x≤advance c b U
    · exact g u b1 x ⟨hx.1,e⟩
    · have y := overlap p q b0 le_rfl b1 l j h (by
        rw [sub_self]
        exact div_nonneg (mul_nonneg p.le (sub_nonneg.mpr j)) (by norm_num))
      exact i b0 w x ⟨le_trans y (le_of_not_ge e),hx.2⟩

theorem back (p : 0<c) (q : c≤1/2) (h : fine S c) :
    ∃L U:ℝ,0≤L ∧ L<U ∧ U≤1 ∧ ∀x∈Icc L U,
      ∃a,S a ∧ a∈Icc (0:ℝ) (1/2) ∧ ∃y∈Icc L U,advance c a y=x := by
  obtain ⟨a,b,δ,u,v,w,g,k⟩ := h
  obtain ⟨L,l,x⟩ := fixed c a p.le q u (le_trans v.le w)
  obtain ⟨U,r,y⟩ := fixed c b p.le q (le_trans u v.le) w
  have m := outputSpan p q u v w l r x y
  have j : L<U := by linarith
  have gap : δ≤c*(U-L)/3 := by linarith only [k,mul_le_mul_of_nonneg_left m p.le]
  have z := cross g p q u w l.1 j.le r.2 gap
  rw [x,y] at z
  exact ⟨L,U,l.1,j,r.2,z⟩

#print axioms outputSpan
#print axioms overlap
#print axioms cross
#print axioms back
end Interval221
