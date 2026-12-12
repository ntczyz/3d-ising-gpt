import Fold151RankBlock
open Finset Tile148 Bridge151 Words151Rank Pauli149 Words151
open scoped BigOperators
noncomputable section
namespace Fold151Rank

variable {I J P B : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype P] [Fintype B]
variable {m R k : ℕ} {l : List I}
local notation "X" => Config (Slab m I)

open Classical in
def touch (l : List I) (x : X) (C : Finset (Slab m I)) : ℝ :=
  if ∀ v ∈ C, safe l x v then 0 else 1

def readCost (l : List I) (x : X) (v : Slab m I) : ℝ :=
  if v.2 ∈ (l.take (rank l (slice x v.1))).toFinset then 1 else 0

theorem budget_sites (l : List I) (x : X) :
    (∑ v, readCost l x v) ≤ value l (word x) := by
  rw [Fintype.sum_prod_type]
  have h (t : Fin m) :
      (∑ i, readCost l x (t,i)) ≤ (rank l (slice x t):ℝ) := by
    simp only [readCost,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,mul_one]
    exact_mod_cast unsafe_count l x t
  refine le_trans (sum_le_sum (fun t _ => h t)) ?_
  simp only [value,score,word_eq,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,add_zero,List.map_ofFn,
    List.sum_ofFn,Nat.cast_add,Nat.cast_sum]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem read_nonneg (l : List I) (x : X) (v : Slab m I) : 0 ≤ readCost l x v := by
  unfold readCost
  split <;> norm_num

def block (v : B → P → Slab m I) (p : P) := univ.image (fun b => v b p)

theorem touch_le (l : List I) (x : X) (v : B → P → Slab m I) (p : P) :
    touch l x (block v p) ≤ ∑ b, readCost l x (v b p) := by
  classical
  unfold touch
  split
  · exact sum_nonneg (fun b _ => read_nonneg _ _ _)
  · rename_i bad
    push_neg at bad
    obtain ⟨j,hj,badV⟩ := bad
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    have e : readCost l x (v b p)=1 := by
      simp only [readCost, List.mem_toFinset,if_pos (not_not.mp badV)]
    rw [←e]
    exact single_le_sum (f:=fun b => readCost l x (v b p))
      (fun _ _ => read_nonneg _ _ _) (mem_univ b)

theorem cover (l : List I) (x : X) (v : B → P → Slab m I)
    (inj : ∀ b, Function.Injective (v b)) :
    (∑ p, touch l x (block v p)) ≤ (Fintype.card B:ℝ)*value l (word x) := by
  refine le_trans (sum_le_sum (fun p _ => touch_le l x v p)) ?_
  rw [sum_comm,←nsmul_eq_mul,←card_univ,←sum_const]
  apply sum_le_sum
  intro b _
  have e : (∑ i ∈ univ.image (v b), readCost l x i) = ∑ p, readCost l x (v b p) := sum_image (fun _ _ _ _ he => inj b he)
  rw [←e]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => read_nonneg _ _ _))
    (budget_sites l x)

theorem error_sum (all : ∀ i, i∈l) (R k : ℕ) (G : Graph (Slab m I) J)
    (v : B → P → Slab m I) (inj : ∀ b, Function.Injective (v b))
    (f : P → X → ℝ) (hf : ∀ p x, |f p x|≤1) :
    |∑ x ∈ lawSet l R k m, W G x *
      (∑ p, (f p x-localMean G (block v p) (f p) x))| ≤
      2*Fintype.card B*(∑ x ∈ lawSet l R k m, W G x*value l (word x)) := by
  classical
  have e (C : Finset (Slab m I)) :
      (∑ x ∈ badSet l R k C, W G x) =
      ∑ x ∈ lawSet l R k m, W G x*touch l x C := by
    simp only [badSet,lawSet,sum_filter]
    apply sum_congr rfl
    intro x _
    unfold touch
    split_ifs <;> simp_all
  simp only [mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have bound := sum_le_sum (s:=univ)
    (fun p _ => block_gap all R k G (block v p) (hf p))
  simp_rw [e,←mul_sum] at bound
  rw [sum_comm] at bound
  refine bound.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [←mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_left (cover l x v inj) (Wpos G x).le]

#print axioms budget_sites
#print axioms touch_le
#print axioms cover
#print axioms error_sum
end Fold151Rank

