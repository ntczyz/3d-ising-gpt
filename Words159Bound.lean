import Words159
open Finset
open scoped BigOperators
noncomputable section
namespace Words159
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {l : List ℝ} {r m y : ℝ} {v : X → ℝ} {o : X}

def ratio (r D E : ℝ) := D/((1+r)*E-r*D)

theorem prepend (rp : 0<r) (ok : Legal l) : Legal (r::l) := by
  intro x h
  rcases List.mem_cons.mp h with e | e
  · exact e.symm ▸ rp
  · exact ok x e

theorem gap {x : ℝ} (xp : 0<x) (rp : 0<r) (l : List ℝ) :
    val (r::l) x-val l x=val l x*(x-1)/(1+r*x) := by
  rw [val]
  field_simp
  ring

theorem ratio_bound (rp : 0<r) (ok : Legal l) (vp : ∀ i,0<v i)
    (top : ∀ i,v i≤v o) :
    0<(1+r)*stat l v-r*stat (r::l) v ∧
    ratio r (stat (r::l) v) (stat l v)≤v o := by
  have localBound (i : X) : (1+r)*val l (v i)-r*val (r::l) (v i) =
      val l (v i)*(1+r)/(1+r*v i) := by
    have k := vp i
    rw [val]
    field_simp
    ring
  let a (i : X) := val l (v i)*(1+r)/(1+r*v i)
  have ap (i : X) : 0<a i := by
    have x := vp i
    have y := positive ok x
    dsimp only [a]
    positivity
  have e : (1+r)*stat l v-r*stat (r::l) v=∑ i,a i := by
    rw [stat,stat,mul_sum,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl (fun i _ => localBound i)
  have d : 0<∑ i,a i := sum_pos' (fun i _ => (ap i).le) ⟨o,mem_univ _,ap o⟩
  rw [ratio,e,div_le_iff d,mul_sum,stat]
  refine ⟨d,sum_le_sum (fun i _ => ?_)⟩
  calc
    _ = v i*a i := by rw [val];dsimp only [a];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (top i) (ap i).le

theorem witness (ok : Legal l) (vp : ∀ i,0<v i) (h : 1≤v o) :
    v o≤stat l v :=
  (high ok h).trans (single_le_sum (s:=univ) (f:=fun i => val l (v i))
    (fun i _ => (positive ok (vp i)).le) (mem_univ o))

theorem trial (rp : 0<r) (ok : Legal l) (vp : ∀ i,0<v i)
    (top : ∀ i,v i≤v o) (cross : v o≤y ∧ y≤1 ∨ 1≤y ∧ y≤v o) :
    min 1 (ratio r (stat (r::l) v) (stat l v)) ≤ y ∧ y ≤ max 1 (stat (r::l) v) := by
  rcases cross with ⟨p,q⟩ | ⟨p,q⟩
  · exact ⟨min_le_of_right_le ((ratio_bound rp ok vp top).2.trans p),le_max_of_le_left q⟩
  · exact ⟨min_le_of_left_le p,le_max_of_le_right
      (q.trans (witness (prepend rp ok) vp (p.trans q)))⟩

theorem certificate (rp : 0<r) (ok : Legal l) (vp : ∀ i,0<v i)
    (top : ∀ i,v i≤v o) (cross : v o≤y ∧ y≤1 ∨ 1≤y ∧ y≤v o)
    (d : (r::l).Nodup) :
    let D := table (signal v) (r::l) 0
    let E := table (signal v) l 0
    min 1 (ratio r D E) ≤ y ∧ y ≤ max 1 D := by
  have nn : ∀ i,0≤v i := fun i => (vp i).le
  dsimp only
  rw [at_zero v nn _ (prepend rp ok) d,at_zero v nn _ ok (List.nodup_cons.mp d).2]
  exact trial rp ok vp top cross

theorem below (rp : 0<r) (ok : Legal l) (vp : ∀ i,0<v i)
    (top : ∀ i,v i≤v o) (h : v o<1) : stat (r::l) v<stat l v := by
  have neg (i : X) : val (r::l) (v i)<val l (v i) := by
    apply sub_neg.mp
    rw [gap (vp i) rp]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (positive ok (vp i)) (sub_neg.mpr ((top i).trans_lt h)))
      (add_pos one_pos (mul_pos rp (vp i)))
  exact sum_lt_sum (fun i _ => (neg i).le) ⟨o,mem_univ _,neg o⟩

#print axioms ratio_bound
#print axioms certificate
#print axioms below
end Words159
