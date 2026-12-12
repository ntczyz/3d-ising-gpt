import Bridge152
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Words151Rank Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {m : ℕ}
variable {A : Finset I} {u w : List I}

open Classical
def kept (R k : ℕ) (l : List I) (m : ℕ) : Finset (States m I) :=
  univ.filter (good l R k)

def defect (G : Graph (Slab (m+1) I) J) (b : ℕ) (A : Finset I)
    (s : Fin (m+1)) (f : States m I → ℝ) (x : States m I) :=
  f x - localMean G (band b s A) f x

theorem exact_good (all : ∀ i, i ∈ u++w) (skip : ∀ i ∈ A, i ∉ u)
    (R k : ℕ) (G : Graph (Slab (m+1) I) J) (b : ℕ) (s : Fin (m+1))
    (f : States m I → ℝ) :
    ∑ x ∈ (kept R k (u++w) m).filter (clear u b s),
        W G x * defect G b A s f x = 0 := by
  classical
  let a := fun x : States m I => if good (u++w) R k x ∧ clear u b s x then (1:ℝ) else 0
  have ext (x : States m I) (z : Config (band b s A)) : a (fill _ x z)=a x := by
    dsimp only [a]
    simp only [clear_same skip]
    by_cases h : clear u b s x
    · have e : good (u++w) R k x ↔ good (u++w) R k (fill _ x z) :=
        pack_same all (ranks_same skip w b s x z h)
      simp [e]
    simp [h]
  rw [kept,filter_filter,sum_filter]
  refine Eq.trans (sum_congr rfl ?_) (event_identity G (band b s A) f a ext)
  intro x _
  dsimp only [a,defect]
  split <;> simp_all only [ite_true,ite_false,mul_one,mul_zero,zero_mul]

theorem fixed_start (all : ∀ i, i ∈ u++w) (skip : ∀ i ∈ A, i ∉ u)
    (R k : ℕ) (G : Graph (Slab (m+1) I) J) (b : ℕ) (s : Fin (m+1))
    {f : States m I → ℝ} (hf : ∀ x, |f x|≤1) :
    |∑ x ∈ kept R k (u++w) m, W G x * defect G b A s f x| ≤
      2 * ∑ x ∈ kept R k (u++w) m, W G x * cost u b s x := by
  classical
  let X := kept R k (u++w) m
  let t (x : States m I) := W G x * defect G b A s f x
  have h : ∑ x ∈ X, (if clear u b s x then t x else 0)=0 := by
    rw [←sum_filter]
    exact exact_good all skip _ _ _ _ _ _
  change |∑ x ∈ X, t x| ≤ _
  rw [←sub_zero (∑ x ∈ X, t x),←h,←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  split
  · rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (Wpos _ _).le
      (sum_nonneg (fun _ _ => hit_nn _ _)))
  · rename_i bad
    rw [sub_zero,show t x = _ from rfl,abs_mul,abs_of_pos (Wpos _ _),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Wpos _ _).le
    have hh := mean_bounded G (band b s A) hf x
    have z := charged bad
    unfold defect
    exact (abs_sub _ _).trans (by linarith [hf x])

def obs (G : Graph (Slab (m+1) I) J) (b : ℕ) (A : Finset I)
    (f : Fin (m+1) → States m I → ℝ) (x : States m I) :=
  ∑ s, defect G b A s (f s) x

theorem all_starts (all : ∀ i, i ∈ u++w) (skip : ∀ i ∈ A, i ∉ u)
    (R k : ℕ) (G : Graph (Slab (m+1) I) J) (b : ℕ)
    {f : Fin (m+1) → States m I → ℝ} (hf : ∀ s x, |f s x|≤1) :
    |∑ x ∈ kept R k (u++w) m, W G x * obs G b A f x| ≤
      2 * b * ∑ x ∈ kept R k (u++w) m, W G x * bill (hit u) (track x) := by
  simp only [obs,mul_sum]
  conv_lhs => arg 1; rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s:=univ) (fun s _ => fixed_start all skip R k G b s (hf s))
  rw [←mul_sum,sum_comm] at h
  simp only [←mul_sum,count] at h
  refine h.trans_eq ?_
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

#print axioms exact_good
#print axioms fixed_start
#print axioms all_starts
end Bridge152
