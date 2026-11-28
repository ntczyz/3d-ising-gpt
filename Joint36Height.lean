import Joint36Mirror
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
namespace Joint36Height
open scoped BigOperators
open Joint36Mirror

abbrev Col := ℕ→Bool
abbrev Twin := Col × Col
def tag (e : Bool) (r : ℕ) := xor e (decide (r%2=1))
theorem tag_next (e : Bool) (r : ℕ) : tag e (r+1)= !tag e r := by
  unfold tag
  by_cases h:r%2=1
  · have hh:(r+1)%2≠1 := by omega
    cases e <;> simp [h,hh]
  · have hh:(r+1)%2=1 := by omega
    cases e <;> simp [h,hh]
theorem tag_flip (e : Bool) (r : ℕ) : tag (!e) r= !tag e r := by
  unfold tag; cases e <;> cases decide (r%2=1) <;> rfl
theorem two_bonds (a b s : Bool) :
  dist a b+dist (xor a s) (xor b (!s))=1 := by
  cases a <;> cases b <;> cases s <;> decide

def agrees (h : ℕ) (e : Bool) (p : Twin) := ∀ r<h, p.2 r=xor (p.1 r) (tag e r)
def vertE (h : ℕ) (a : Col) := ∑ r ∈ Finset.range (h-1), dist (a r) (a (r+1))
def across (h : ℕ) (a b : Col) := ∑ r ∈ Finset.range h, dist (a r) (b r)
theorem paired_vertical (h : ℕ) (e : Bool) (p : Twin) (hp : agrees h e p) :
  vertE h p.1+vertE h p.2=h-1 := by
  unfold vertE
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ _r ∈ Finset.range (h-1), 1 := by
      apply Finset.sum_congr rfl; intro r hr
      have hi:=Finset.mem_range.mp hr
      rw [hp r (by omega),hp (r+1) (by omega),tag_next,two_bonds]
    _ = _ := by simp

theorem paired_horizontal (h : ℕ) (e : Bool) (p q : Twin)
    (hp : agrees h e p) (hq : agrees h (!e) q) :
    across h p.1 q.1+across h p.2 q.2=h := by
  unfold across
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ _r ∈ Finset.range h, 1 := by
      apply Finset.sum_congr rfl; intro r hr
      have hi:=Finset.mem_range.mp hr
      rw [hp r hi,hq r hi,tag_flip,two_bonds]
    _ = _ := by simp

theorem on_seam (a e : Bool) : dist a (xor a e)=e.toNat := by cases a <;> cases e <;> decide
theorem seam_count (a : ℕ) (e : Bool) :
    (∑ r ∈ Finset.range (2*a+1), (tag e r).toNat)=a+e.toNat := by
  induction a with
  | zero => cases e <;> simp [tag]
  | succ a ih =>
    rw [show 2*(a+1)+1=((2*a+1)+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,tag_next e (2*a+1)]
    cases tag e (2*a+1) <;> simp <;> omega
theorem middle (a : ℕ) (e : Bool) (p : Twin) (hp : agrees (2*a+1) e p) :
    across (2*a+1) p.1 p.2 = a+e.toNat := by
  rw [←seam_count a e]
  apply Finset.sum_congr rfl
  intro r hr
  rw [hp r (Finset.mem_range.mp hr),on_seam]

def valid (h : ℕ) (e : Bool) : List Twin → Prop
 | [] => True
 | p::t => agrees h e p ∧ valid h (!e) t
def extendE (h : ℕ) (p : Twin) : List Twin → ℕ
 | [] => 0
 | q::t => vertE h q.1+vertE h q.2+across h p.1 q.1+across h p.2 q.2+extendE h q t
def edgeE (h : ℕ) (p : Twin) (t : List Twin) :=
  across h p.1 p.2+vertE h p.1+vertE h p.2+extendE h p t
theorem extend_count (h : ℕ) (e : Bool) (p : Twin) (s : List Twin) (hp : agrees h e p)
  (hs : valid h (!e) s) : extendE h p s=((h-1)+h)*s.length := by
  induction s generalizing e p with
  | nil => simp [extendE]
  | cons q s ih =>
    obtain ⟨hq,ht⟩:=hs
    rw [extendE,paired_vertical h (!e) q hq,ih (!e) q hq ht]
    have hc:=paired_horizontal h e p q hp hq
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem physical_edges (a : ℕ) (e : Bool) (p : Twin) (s : List Twin)
    (hyp : valid (2*a+1) e (p::s)) :
    edgeE (2*a+1) p s=(4*a+1)*s.length + 3*a + e.toNat := by
  obtain ⟨hp,hs⟩:=hyp
  rw [edgeE,middle a e p hp,extend_count _ e p s hp hs]
  have hv:=paired_vertical _ e p hp
  rw [show (2*a+1-1)+(2*a+1)=4*a+1 by omega]
  omega

def pairTest (h : ℕ) (e : Bool) (p : Twin) : ℝ :=
  ∏ r ∈ Finset.range h, f (tag e r) (p.1 r) (p.2 r)
def test (h : ℕ) (e : Bool) : List Twin → ℝ
 | [] => 1
 | p::s => pairTest h e p*test h (!e) s
theorem pair_support (h : ℕ) (e : Bool) (p : Twin) (hp : pairTest h e p≠0) : agrees h e p := by
  intro r hr
  by_contra z
  have hh : pairTest h e p=0 := Finset.prod_eq_zero (Finset.mem_range.mpr hr)
      (show f (tag e r) (p.1 r) (p.2 r)=0 by simp [f,z])
  exact hp hh
theorem support (h : ℕ) (e : Bool) (s : List Twin) (hp : test h e s≠0) : valid h e s := by
  induction s generalizing e with
  | nil => trivial
  | cons p s ih =>
    change pairTest h e p * test h (!e) s ≠ 0 at hp
    exact ⟨pair_support _ _ _ (left_ne_zero_of_mul hp),ih _ (right_ne_zero_of_mul hp)⟩
theorem transverse (q : ℝ) (a : ℕ) (e : Bool) (p : Twin) (s : List Twin) :
    q^(edgeE (2*a+1) p s)*test (2*a+1) e (p::s) =
    q^((4*a+1)*s.length+3*a+e.toNat)*test (2*a+1) e (p::s) := by
  by_cases hh : test (2*a+1) e (p::s)=0
  · simp [hh]
  · rw [physical_edges a e p s (support _ _ _ hh)]
def rowTags (h : ℕ) (e : Bool) := (List.range h).map (tag e)
def rowPairs (h : ℕ) (p : Twin) := (List.range h).map fun r => (p.1 r,p.2 r)
def tags (h : ℕ) (e : Bool) : ℕ→List Bool
 | 0 => []
 | n+1 => rowTags h e ++ tags h (!e) n
def values (h : ℕ) (s : List Twin) := s.bind (rowPairs h)

theorem mode_join (es fs : List Bool) (x y : List P) (ht : x.length=es.length) :
    mode (es++fs) (x++y)=mode es x*mode fs y := by
  induction es generalizing x with
  | nil =>
    have h : x=[] := List.length_eq_zero.mp ht
    subst x; simp [mode]
  | cons e es ih =>
    cases x with
    | nil => simp at ht
    | cons p t => simp [mode,ih t (Nat.succ.inj ht),mul_assoc]

theorem one_column (h : ℕ) (e : Bool) (p : Twin) :
    mode (rowTags h e) (rowPairs h p)=pairTest h e p := by
  induction h with
  | zero => simp [rowTags,rowPairs,pairTest,mode]
  | succ h ih =>
    simp only [rowTags,rowPairs,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [mode_join _ _ _ _ (by simp),pairTest,Finset.prod_range_succ (n:=h)]
    change mode (rowTags h e) (rowPairs h p) * (f _ _ _ * 1)=_
    rw [ih,mul_one]; rfl

theorem flat_size (h : ℕ) (s : List Twin) : (values h s).length=h*s.length := by
  induction s with
  | nil => simp [values]
  | cons p t ih =>
    change (rowPairs h p ++ values h t).length=_
    simp [rowPairs,ih,Nat.mul_succ]; omega

theorem tags_size (h : ℕ) (e : Bool) (n : ℕ) : (tags h e n).length=h*n := by
  induction n generalizing e with
  | zero => simp [tags]
  | succ n ih => simp [tags,rowTags,ih,Nat.mul_succ,Nat.add_comm]

theorem flat_test (h : ℕ) (e : Bool) (s : List Twin) :
    mode (tags h e s.length) (values h s)= test h e s := by
  induction s generalizing e with
  | nil => rfl
  | cons p t ih =>
    change mode (rowTags h e ++ tags h (!e) t.length)
      (rowPairs h p ++ values h t)=_
    rw [mode_join _ _ _ _ (by simp [rowTags,rowPairs]),one_column,ih]
    rfl

theorem longitudinal (q : ℝ) (h : ℕ) (e : Bool) (s : List Twin) :
    longSum q (values h s) (mode (tags h e s.length)) =
    (1-q^2)^(h*s.length)*test h e s := by
  rw [Joint36Mirror.longitudinal _ _ _ (by rw [flat_size,tags_size]),flat_size,flat_test]
-- At q=1 the longitudinal kernel is identically one: sum over the whole free end.
theorem free_zero (h : ℕ) (e : Bool) (s : List Twin) (hn : h*s.length≠0) :
    longSum 1 (values h s) (mode (tags h e s.length))=0 := by
  rw [longitudinal]
  simp [hn]def rowRev (a : ℕ) (p : Twin) : Twin :=
  (fun r => p.1 (2*a-r),fun r => p.2 (2*a-r))
theorem row_parity (a r : ℕ) (hr : r<2*a+1) (e : Bool) :
    tag e (2*a-r)=tag e r := by
  unfold tag; rw [show (2*a-r)%2=r%2 by omega]
theorem row_pair (a : ℕ) (e : Bool) (p : Twin) :
    pairTest (2*a+1) e (rowRev a p)=pairTest (2*a+1) e p := by
  unfold pairTest
  rw [←Finset.prod_range_reflect (fun r => f (tag e r) (p.1 r) (p.2 r)) (2*a+1)]
  apply Finset.prod_congr rfl; intro r hr
  simp [rowRev,row_parity a r (Finset.mem_range.mp hr)]
theorem row_symmetric (a : ℕ) (e : Bool) (s : List Twin) :
    test (2*a+1) e (s.map (rowRev a))=test (2*a+1) e s := by
  induction s generalizing e with
  | nil => rfl
  | cons p t ih => simp [test,row_pair,ih]
def reversed (p : Twin) : Twin := (p.2,p.1)
def flipAll (p : Twin) : Twin := (fun r => !p.1 r,fun r => !p.2 r)
def colSign (h : ℕ) (e : Bool) : ℝ := ∏ r ∈ Finset.range h,sgn (tag e r)
theorem col_sq (h : ℕ) (e : Bool) : (colSign h e)^2=1 := by
  unfold colSign
  rw [← Finset.prod_pow]
  have f1 (r : ℕ) : (sgn (tag e r))^2=1 := by cases tag e r <;> norm_num [sgn]
  simp [f1]
theorem swap_col (h : ℕ) (e : Bool) (p : Twin) :
    pairTest h e (reversed p)=colSign h e * pairTest h e p := by
  unfold pairTest colSign reversed
  simp only
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro r _
  exact swap_f _ _ _
def orientation (h : ℕ) (e : Bool) : ℕ → ℝ
 | 0 => 1
 | n+1 => colSign h e * orientation h (!e) n
theorem orientation4 (h : ℕ) (e : Bool) (n : ℕ) : orientation h e (n+4)=orientation h e n := by
  simp only [orientation,Bool.not_not]
  have he:=col_sq h e
  have hn:=col_sq h (!e)
  calc
    _=(colSign h e)^2 * (colSign h (!e))^2 * orientation h e n := by ring
    _=_ := by rw [he,hn,one_mul,one_mul]
theorem orientation_sym (h : ℕ) (e : Bool) (n : ℕ) : orientation h e (4*n)=1 := by
  induction n with
  | zero => simp [orientation]
  | succ n ih => rw [Nat.mul_succ,orientation4,ih]

theorem column_action (h : ℕ) (e : Bool) (s : List Twin) :
    test h e (s.map reversed)=orientation h e s.length *test h e s := by
  induction s generalizing e with
  | nil => simp [test,orientation]
  | cons p t ih => simp only [List.map_cons,List.length_cons,test,orientation,swap_col,ih]; ring
theorem column_symmetric (h : ℕ) (e : Bool) (s : List Twin) (m : ℕ) (hh : s.length=4*m) :
    test h e (s.map reversed)=test h e s := by rw [column_action,hh,orientation_sym,one_mul]

theorem spin_pair (h : ℕ) (e : Bool) (p : Twin) :
    pairTest h e (flipAll p)=(-1)^h*pairTest h e p := by
  unfold pairTest flipAll
  simp only [opposite,←neg_one_mul (f _ _ _),Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
theorem spin_action (h : ℕ) (e : Bool) (s : List Twin) :
    test h e (s.map flipAll)=(-1)^(h*s.length)*test h e s := by
  induction s generalizing e with
  | nil => simp [test]
  | cons p t ih =>
    simp only [List.map_cons,List.length_cons,test,spin_pair,ih,Nat.mul_succ,pow_add]
    ring
theorem spin_symmetric (h : ℕ) (e : Bool) (s : List Twin) (m : ℕ) (hh : s.length=4*m) :
    test h e (s.map flipAll)=test h e s := by
  rw [spin_action,hh,show h*(4*m)=2*(2*h*m) by ring, pow_mul]
  norm_num
-- D V acts on observables. This is the transpose of the physical transfer V D.
theorem physical_left_mode (q : ℝ) (a : ℕ) (e : Bool) (p : Twin) (s : List Twin) :
    q^(edgeE (2*a+1) p s) *
      longSum q (values (2*a+1) (p::s)) (mode (tags (2*a+1) e (p::s).length))
     = ((1-q^2)^((2*a+1)*(s.length+1))*q^((4*a+1)*s.length+3*a+e.toNat)) *
         test (2*a+1) e (p::s) := by
  rw [longitudinal,List.length_cons]
  rw [←mul_assoc,mul_comm (q^(edgeE _ _ _)),mul_assoc,transverse,←mul_assoc]

def seed (e : Bool) : Twin := (fun _ => false,fun r => tag e r)
def witness (e : Bool) : ℕ → List Twin
 | 0 => []
 | n+1 => seed e :: witness (!e) n
theorem witness_one (h : ℕ) (e : Bool) (n : ℕ) : test h e (witness e n)=1 := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp [test,witness,seed,pairTest,ih,f,sgn]
theorem different (h : ℕ) (e : Bool) (n : ℕ) (pos : 0<h) :
    test h (!e) (witness e (n+1))=0 := by
  have z : pairTest h (!e) (seed e)=0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr pos)
    cases e <;> simp [seed,tag,f]
  simp [test,witness,z]

theorem exponent_pair (a n : ℕ) :
    ((4*a+1)*n+3*a)+((4*a+1)*n+3*a+1)
    = (2*(n+1))*(2*a)+((2*n+1)*(2*a+1)) := by ring
-- In units of the reciprocal-pair centre, the factor is independent of both sizes.
theorem normalized (K L : ℝ) (hL : 0<L) :
    (L + L*Real.exp (-(2*K))) / Real.sqrt (L*(L*Real.exp (-(2*K)))) =
      2*Real.cosh K := by
  have ee : Real.exp (-(2*K)) = (Real.exp (-K))^2 := by
    rw [show -(2*K)=-K+(-K) by ring,Real.exp_add,pow_two]
  have ep : 0<Real.exp (-K) := Real.exp_pos _
  have ep' : Real.exp K * Real.exp (-K)=1 := by rw [←Real.exp_add,show K + -K = 0 by ring,Real.exp_zero]
  rw [ee,show L*(L*Real.exp (-K)^2)=(L*Real.exp (-K))^2 by ring,
      Real.sqrt_sq (mul_pos hL ep).le,Real.cosh_eq]
  apply (div_eq_iff (mul_ne_zero hL.ne' ep.ne')).2
  nlinarith [congrArg (fun y:ℝ => L*y) ep']
end Joint36Height










