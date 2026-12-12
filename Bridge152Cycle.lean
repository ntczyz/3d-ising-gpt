import Bridge152Event
import Bridge151Centers
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Words151Rank Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

-- Indices are arrival times. Every layer has a successor, even the last one.
def torus (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (m : ℕ) : Graph (Slab (m+1) I) (Links m E) where
  src e := some (e.1, match e.2 with
    | .inl i => i
    | .inr p => p.val.1)
  dst e := match e.2 with
    | .inl i => some (e.1 + 1,i)
    | .inr p => some (e.1,p.val.2)
  bond e a b := match e.2 with
    | .inl _ => edge t a b
    | .inr _ => if a=b then q else q⁻¹
  pos e a b := by
    rcases e with ⟨j,_|_⟩
    · exact div_pos (pair_range t ht lt a b) (by norm_num)
    · dsimp; split <;> positivity

theorem cyclic_weight (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (x : States m I) :
    W (torus t q ht lt hq E m) x =
      ∏ j, T t q E (slice x j) (slice x (j+1)) := by
  have e : W (torus t q ht lt hq E m) x =
      ∏ j, V t (slice x j) (slice x (j+1)) * boltzmann q E (slice x j) := by
    rw [W,Fintype.prod_prod_type]
    apply prod_congr rfl
    intro j _
    rw [Fintype.prod_sum_type]
    have h : (∏ e : E, if slice x j e.val.1=slice x j e.val.2 then q else q⁻¹) =
        boltzmann q E (slice x j) := prod_coe_sort E
          (fun e => if slice x j e.1=slice x j e.2 then q else q⁻¹)
    rw [←h]
    rfl
  have sh : (∏ j, half q E (slice x (j+1)))=∏ j, half q E (slice x j) :=
    Equiv.prod_comp (Equiv.addRight (1:Fin (m+1))) (fun j => half q E (slice x j))
  rw [e]
  simp only [T,Matrix.mul_diagonal,Matrix.diagonal_mul,prod_mul_distrib,←half_square q hq,
    prod_pow,sh]
  ring

theorem end_plus {R k : ℕ} {l : List I} {x : States m I} (h : good l R (k+1) x) :
    slice x (Fin.last m) = plus := by
  obtain ⟨r,hr⟩ := pack_ends plus (words R l) k _ h
  rw [track,List.ofFn_succ',List.concat_eq_append] at hr
  have a := congrArg List.reverse hr
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at a
  exact (List.cons.inj a).1

theorem previous_cycle {x : States m I} (e : slice x (Fin.last m)=plus)
    (j : Fin (m+1)) : previous plus (slice x) (j+1) = slice x j := by
  cases j using Fin.lastCases with
  | last => rw [Fin.last_add_one,e]; simp [previous]
  | cast j =>
    have step : j.castSucc+1=j.succ := by
      apply Fin.ext
      have hj := j.isLt
      have g : (1:Fin (m+1)).val=1 := by
        change (1:ℕ)%(m+1)=1
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add,g,Fin.coe_castSucc,Fin.val_succ,Nat.mod_eq_of_lt (by omega)]
    rw [step,previous,dif_pos (show 0 < j.succ.val by simp)]
    rfl

theorem actual {R k : ℕ} {l : List I} {x : States m I} (h : good l R (k+1) x)
    (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q) (E : Finset (I × I)) :
    W (torus t q ht lt hq E m) x = productPath (T t q E) plus (track x) := by
  rw [cyclic_weight,track,path_fn]
  have sh := Equiv.prod_comp (Equiv.addRight (1:Fin (m+1)))
    (fun j => T t q E (previous plus (slice x) j) (slice x j))
  apply Eq.trans _ sh
  apply prod_congr rfl
  intro j _
  change _ = T t q E (previous plus (slice x) (j+1)) (slice x (j+1))
  rw [previous_cycle (end_plus h)]

theorem track_injective : Function.Injective (track (I:=I) (m:=m)) := by
  intro x y e
  have h : slice x=slice y := List.ofFn_inj.mp e
  funext z
  exact congrFun (congrFun h z.1) z.2

theorem fixed_sum (R k : ℕ) (l : List I) (m : ℕ) (f : List (Config I) → ℝ) :
    (∑ x ∈ kept R k l m, f (track x)) =
      ∑ w ∈ (pack plus (words R l) k).filter (fun w => w.length=m+1), f w := by
  classical
  refine sum_bij (fun x _ => track x) ?_ (fun _ _ _ _ h => track_injective h) ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,List.length_ofFn _⟩
  · intro w hw
    obtain ⟨a,b⟩ := mem_filter.mp hw
    let x : States m I := fun z => w.get (Fin.cast b.symm z.1) z.2
    have eq : track x = w := by
      have h (n : ℕ) (hn : w.length=n) : List.ofFn (fun i : Fin n => w.get (Fin.cast hn.symm i)) = w := by
        subst n; exact List.ofFn_get w
      exact h _ b
    refine ⟨x,?_,eq⟩
    rw [kept,mem_filter]
    exact ⟨mem_univ _,show good l R k x from by rw [good,eq]; exact a⟩

#print axioms cyclic_weight
#print axioms end_plus
#print axioms actual
#print axioms fixed_sum
end Bridge152
