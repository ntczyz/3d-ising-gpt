import Fold151RankMean
import Words151Rank
open Finset Tile148 Bridge151 Words151Rank Pauli149 Words151
open scoped BigOperators
noncomputable section
namespace Fold151Rank

section Finite
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J]

def localMean (G : Graph S J) (C : Finset S) (f : Config S → ℝ) (x : Config S) :=
  (∑ s : Config C, W G (fill C x s)*f (fill C x s)) /
  (∑ s : Config C, W G (fill C x s))

theorem Wpos (G : Graph S J) (x : Config S) : 0<W G x :=
  prod_pos (fun e _ => G.pos e _ _)

theorem Zpos (G : Graph S J) (C : Finset S) (x : Config S) :
    0 < ∑ s : Config C, W G (fill C x s) :=
  sum_pos (fun _ _ => Wpos _ _) univ_nonempty

theorem nested_fill (C : Finset S) (x : Config S) (s u : Config C) :
    fill C (fill C x s) u = fill C x u := by
  funext i
  by_cases h : i ∈ C <;> simp [fill,h]

theorem mean_exterior (G : Graph S J) (C : Finset S) (f : Config S → ℝ)
    (x : Config S) (s : Config C) :
    localMean G C f (fill C x s)=localMean G C f x := by
  simp only [localMean,nested_fill]

theorem mean_bounded (G : Graph S J) (C : Finset S) {f : Config S → ℝ}
    (hf : ∀ x, |f x|≤1) (x : Config S) : |localMean G C f x| ≤ 1 := by
  rw [localMean,abs_div, abs_of_pos (Zpos G C x),div_le_one (Zpos G C x)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro s _
  rw [abs_mul,abs_of_pos (Wpos _ _)]
  exact mul_le_of_le_one_right (Wpos _ _).le (hf _)

theorem conditional_identity (G : Graph S J) (C : Finset S)
    (f : Config S → ℝ) (x : Config S) :
    ∑ s : Config C, W G (fill C x s) *
      (f (fill C x s)-localMean G C f (fill C x s))=0 := by
  simp only [mean_exterior,mul_sub,sum_sub_distrib,←sum_mul]
  rw [localMean,mul_div_cancel₀ _ (Zpos G C x).ne',sub_self]

theorem event_identity (G : Graph S J) (C : Finset S) (f : Config S → ℝ)
    (b : Config S → ℝ) (ext : ∀ x s, b (fill C x s)=b x) :
    ∑ x, W G x*b x*(f x-localMean G C f x)=0 := by
  let y := fun x => W G x * b x * (f x-localMean G C f x)
  have e (x : Config S) : (∑ s : Config C, y (fill C x s))=0 := by
    have id (s : Config C) :
        y (fill C x s)=b x*(W G (fill C x s)*
          (f (fill C x s)-localMean G C f (fill C x s))) := by
      dsimp only [y]
      rw [ext]
      ring
    simp only [id,←mul_sum,conditional_identity,mul_zero]
  have q := regroup C y
  simp only [e,sum_const_zero] at q
  exact (mul_eq_zero.mp q.symm).resolve_left
    (by exact_mod_cast (Fintype.card_pos (α:=Config C)).ne')

end Finite

section Slabs
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable {m R k : ℕ} {l : List I}
local notation "X" => Config (Slab m I)

open Classical in
def okSet (l : List I) (R k : ℕ) (C : Finset (Slab m I)) : Finset X :=
  univ.filter (fun x => (∀ v∈C, safe l x v) ∧ allowed l R k x)
open Classical in
def badSet (l : List I) (R k : ℕ) (C : Finset (Slab m I)) : Finset X :=
  univ.filter (fun x => ¬ (∀ v∈C, safe l x v) ∧ allowed l R k x)
open Classical in
def lawSet (l : List I) (R k m : ℕ) : Finset (Config (Slab m I)) :=
  univ.filter (allowed l R k)

theorem exact_block (all : ∀ i, i∈l) (R k : ℕ)
    (G : Graph (Slab m I) J) (C : Finset (Slab m I)) (f : X → ℝ) :
    ∑ x ∈ okSet l R k C, W G x * (f x-localMean G C f x)=0 := by
  classical
  let b (x : X) := if (∀ v∈C, safe l x v) ∧ allowed l R k x then (1:ℝ) else 0
  have ext (x : X) (s : Config C) : b (fill C x s)=b x := by
    dsimp only [b]
    simp only [safe_fill all]
  rw [okSet,sum_filter]
  refine Eq.trans (sum_congr rfl ?_) (event_identity G C f b ext)
  intro x _
  dsimp only [b]
  split <;> simp_all only [mul_one,mul_zero,zero_mul,ite_true,ite_false]

theorem block_gap (all : ∀ i, i∈l) (R k : ℕ)
    (G : Graph (Slab m I) J) (C : Finset (Slab m I)) {f : X → ℝ}
    (hf : ∀ x, |f x|≤1) :
    |∑ x ∈ lawSet l R k m, W G x * (f x-localMean G C f x)| ≤
    2*∑ x ∈ badSet l R k C, W G x := by
  classical
  have parts : lawSet l R k m = okSet l R k C ∪ badSet l R k C := by
    ext x
    simp only [lawSet,okSet,badSet,mem_filter,mem_univ,true_and,mem_union]
    tauto
  have dis : Disjoint (okSet l R k C) (badSet l R k C) := by
    rw [Finset.disjoint_left]
    intro x a b
    exact (mem_filter.mp b).2.1 (mem_filter.mp a).2.1
  rw [parts,sum_union dis,exact_block all,zero_add,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [abs_mul,abs_of_pos (Wpos _ _),mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (Wpos _ _).le
  exact (abs_sub _ _).trans (by linarith [hf x,mean_bounded G C hf x])

theorem actual_block (all : ∀ i, i∈l) (R k : ℕ)
    (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (C : Finset (Slab m I)) (f : X → ℝ) :
    ∑ x ∈ okSet l R k C, productPath (T t q E) plus (word x) *
      (f x-localMean (slabGraph t q ht lt hq E m) C f x)=0 := by
  simp only [←slab_weight t q ht lt hq]
  exact exact_block all R k _ _ _

end Slabs

#print axioms conditional_identity
#print axioms event_identity
#print axioms exact_block
#print axioms block_gap
#print axioms actual_block
end Fold151Rank

