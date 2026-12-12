import Bridge151Group
import Words151
open scoped BigOperators Matrix
open Words151 Pauli149 Tile148 Finset
noncomputable section
namespace Bridge151
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

abbrev Slab (m : ℕ) (I : Type*) := Fin m × I

def arrival (m : ℕ) (j : Fin (m+1)) (i : I) : Option (Slab m I) :=
  if h : j.val < m then some (⟨j.val,h⟩,i) else none

def departure (m : ℕ) (j : Fin (m+1)) (i : I) : Option (Slab m I) :=
  if h : 0 < j.val then some (⟨j.val-1,by omega⟩,i) else none

def arrive (x : Config (Slab m I)) (j : Fin (m+1)) : Config I :=
  fun i => bit x (arrival m j i)
def depart (x : Config (Slab m I)) (j : Fin (m+1)) : Config I :=
  fun i => bit x (departure m j i)
def slice (x : Config (Slab m I)) (j : Fin m) : Config I := fun i => x (j,i)
def word (x : Config (Slab m I)) := List.ofFn (arrive x)

theorem arrive_cast (x : Config (Slab m I)) (j : Fin m) :
    arrive x j.castSucc = slice x j := by
  funext i
  simp [arrive,slice,arrival,bit,j.isLt]
theorem depart_succ (x : Config (Slab m I)) (j : Fin m) :
    depart x j.succ = slice x j := by
  funext i
  simp [depart,slice,departure,bit]
theorem arrive_last (x : Config (Slab m I)) : arrive x (Fin.last m) = plus := by
  funext i
  simp [arrive,arrival,bit,plus]
theorem depart_first (x : Config (Slab m I)) : depart x 0 = plus := by
  funext i
  simp [depart,departure,bit,plus]

theorem word_eq (x : Config (Slab m I)) : word x = List.ofFn (slice x) ++ [plus] := by
  simp only [word,List.ofFn_succ',arrive_cast,arrive_last,List.concat_eq_append]

theorem word_injective : Function.Injective (word (m:=m) (I:=I)) := by
  intro x y h
  rw [word_eq,word_eq] at h
  have eq : slice x=slice y := List.ofFn_inj.mp (List.append_cancel_right h)
  funext z
  exact congrFun (congrFun eq z.1) z.2

theorem reindex (m : ℕ) (f : List (Config I) → ℝ) :
    (∑ x : Config (Slab m I), f (word x)) = ∑ w ∈ bridges plus m, f w := by
  refine sum_bij (fun x _ => word x) ?_ (fun _ _ _ _ h => word_injective h) ?_ (fun _ _ => rfl)
  · intro x _
    dsimp only
    rw [word_eq,bridge_iff]
    exact ⟨_,List.length_ofFn _,rfl⟩
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := (bridge_iff ..).mp hb
    subst m
    refine ⟨fun z => t.get z.1 z.2,mem_univ _,?_⟩
    dsimp only
    rw [word_eq]
    exact congrArg (fun l => l ++ [plus]) (List.ofFn_get t)

def previous {n : ℕ} (x : Config I) (v : Fin n → Config I) (j : Fin n) :=
  if h : 0<j.val then v ⟨j.val-1,by omega⟩ else x

theorem previous_succ {n : ℕ} (x : Config I) (v : Fin (n+1) → Config I) (j : Fin n) :
    previous x v j.succ = previous (v 0) (fun k : Fin n => v k.succ) j := by
  simp only [previous,Fin.val_succ,dif_pos (Nat.zero_lt_succ _),Nat.add_sub_cancel]
  split
  · rename_i h
    apply congrArg v
    apply Fin.ext
    simp; omega
  · rename_i h
    apply congrArg v
    apply Fin.ext
    simp; omega

theorem path_fn (M : Mat I) (x : Config I) {n : ℕ} (v : Fin n → Config I) :
    productPath M x (List.ofFn v) = ∏ j, M (previous x v j) (v j) := by
  induction n generalizing x with
  | zero => simp [productPath]
  | succ n ih =>
    rw [List.ofFn_succ,productPath,ih,Fin.prod_univ_succ]
    have h : previous x v 0=x := by simp [previous]
    simp only [h,previous_succ]

theorem prev_eq (x : Config (Slab m I)) (j : Fin (m+1)) :
    previous plus (arrive x) j = depart x j := by
  cases j using Fin.cases with
  | zero => simp [previous,depart_first]
  | succ j =>
    rw [depart_succ,←arrive_cast,previous,dif_pos (show 0 < j.succ.val by simp)]
    rfl

theorem path_transfer (t q : ℝ) (hq : 0 < q) (E : Finset (I × I)) (x : Config (Slab m I)) :
    productPath (T t q E) plus (word x) =
      ∏ j, V t (depart x j) (arrive x j) * boltzmann q E (arrive x j) := by
  have equal : (∏ j, half q E (depart x j)) = ∏ j, half q E (arrive x j) := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc (fun j => half q E (arrive x j))]
    simp only [depart_first,depart_succ,arrive_cast,arrive_last,mul_comm]
  rw [word,path_fn]
  simp only [prev_eq,T,Matrix.mul_diagonal,Matrix.diagonal_mul,prod_mul_distrib,
    ←half_square q hq,prod_pow,equal]
  ring

#print axioms reindex
#print axioms path_transfer
end Bridge151
