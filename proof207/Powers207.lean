import Eliminate207
namespace Joint207
open Finset
open scoped BigOperators
noncomputable section

variable {E J : Type} [Field E] [CharZero E] [Fintype J] [DecidableEq J] {n : ℕ}

theorem Flow.prod (f : Flow E) (x : J → E) (s : Finset J) :
    f.d (∏ j ∈ s, x j) = ∑ j ∈ s, f.d (x j) * ∏ t ∈ s.erase j, x t := by
  induction s using Finset.induction_on with
  | empty => simp [f.d_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,f.rule,ih,sum_insert hi,erase_insert hi,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact hi hj
    rw [erase_insert_of_ne (Ne.symm ne),prod_insert (fun h => hi (mem_of_mem_erase h))]
    ring

namespace Primitives
variable (P : Primitives E J)

abbrev Idx (J : Type) (n : ℕ) := J → Fin (n+1)
def mon (a : Idx J n) : E := ∏ j, P.x j ^ (a j).val
def weight (a : Idx J n) := ∑ j, (a j).val
def dec (a : Idx J n) (j : J) : Idx J n := fun t =>
  if t = j then ⟨(a t).val-1,by have := (a t).isLt;omega⟩ else a t

theorem degree_down (a : Idx J n) (j : J) (h : 0 < (a j).val) :
    weight a = weight (dec a j) + 1 := by
  unfold weight
  rw [←sum_erase_add _ (fun t => (a t).val) (mem_univ j),
    ←sum_erase_add _ (fun t => (dec a j t).val) (mem_univ j)]
  have he : ∑ t ∈ univ.erase j, (dec a j t).val = ∑ t ∈ univ.erase j, (a t).val := by
    apply sum_congr rfl
    intro t ht
    simp [dec,(mem_erase.mp ht).1]
  rw [he]
  simp only [dec,if_true]
  omega

theorem recover {a b : Idx J n} (j : J)
    (ha : 0 < (a j).val) (hb : 0 < (b j).val) (h : dec a j = dec b j) :
    a = b := by
  funext t
  have g := congrFun h t
  by_cases he : t = j
  · subst t
    have e := congrArg Fin.val g
    simp only [dec,if_true] at e
    exact Fin.ext (by omega)
  · simpa [dec,he] using g

theorem term (a : Idx J n) (j : J) :
    P.f.d (P.x j ^ (a j).val) * (∏ t ∈ univ.erase j, P.x t ^ (a t).val) =
    (((a j).val:E) * P.f.d (P.x j)) * P.mon (dec a j) := by
  have he : (∏ t ∈ univ.erase j, P.x t ^ (dec a j t).val) =
      ∏ t ∈ univ.erase j, P.x t ^ (a t).val := by
    apply prod_congr rfl
    intro t ht
    simp [dec,(mem_erase.mp ht).1]
  unfold mon
  rw [←prod_erase_mul _ _ (mem_univ j),he]
  have e : (dec a j j).val = (a j).val-1 := by simp [dec]
  rw [e]
  generalize (a j).val = m
  cases m with
  | zero => simp [P.f.d_one]
  | succ m =>
    rw [P.f.dpow,Nat.add_sub_cancel,nsmul_eq_mul]
    ring

def entry (a b : Idx J n) (j : J) := if b = dec a j then (a j).val else 0

theorem entry_pos {a b : Idx J n} {j : J} (h : entry a b j ≠ 0) :
    b = dec a j ∧ 0 < (a j).val := by
  unfold entry at h
  split at h
  · exact ⟨by assumption,Nat.pos_of_ne_zero h⟩
  · exact False.elim (h rfl)

def system (n : ℕ) : Steps P (Idx J n) where
  v := P.mon
  deg := weight
  base := by
    refine ⟨fun _ => 0,by simp [mon],?_⟩
    intro i hi
    funext j
    have hh : (i j).val ≤ weight i := single_le_sum (fun k _ => Nat.zero_le (i k).val)
      (mem_univ j)
    exact Fin.ext (show (i j).val = 0 by omega)
  N := entry
  below := by
    intro i k j h
    obtain ⟨rfl,hp⟩ := entry_pos h
    exact degree_down i j hp
  witness := by
    intro i h
    obtain ⟨j,hj⟩ : ∃ j, 0 < (i j).val := by
      by_contra! e
      have eq : weight i = 0 := sum_eq_zero (fun k _ => Nat.eq_zero_of_le_zero (e k))
      omega
    refine ⟨dec i j,j,by simp [entry,hj.ne'],?_⟩
    intro t ht
    obtain ⟨he,hp⟩ := entry_pos ht
    exact recover j hp hj he.symm
  chain := by
    intro a
    rw [mon,P.f.prod,sum_comm]
    apply sum_congr rfl
    intro j _
    rw [P.term]
    rw [sum_eq_single (dec a j)]
    · simp [entry]
    · intro b _ hn
      simp [entry,hn]
    · simp

theorem independent (n : ℕ) : LinearIndependent P.K (fun i : Idx J n => P.mon i) :=
  (P.system n).free

#print axioms Flow.prod
#print axioms degree_down
#print axioms recover
#print axioms term
#print axioms independent
end Primitives
end
end Joint207
