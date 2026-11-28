import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
namespace Wick99
open scoped BigOperators
noncomputable section
def pairCount : ℕ → ℕ
 | 0 => 1
 | n+1 => (2*n+1)*pairCount n
theorem square_count (n : ℕ) : pairCount n ^2 ≤ (2*n).factorial := by
 induction n with
 | zero => decide
 | succ n ih =>
   rw [show 2*(n+1)=(2*n+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ (2*n)]
   calc
    pairCount (n+1)^2=(2*n+1)*((2*n+1)*pairCount n^2) := by rw [pairCount]; ring
    _ ≤ (2*n+2)*((2*n+1)*(2*n).factorial) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ ih)
theorem factorial_split (n : ℕ) : 2^n*n.factorial*pairCount n=(2*n).factorial := by
 induction n with
 | zero => decide
 | succ n ih =>
   rw [pow_succ,Nat.factorial_succ,pairCount,show 2*(n+1)=(2*n+1)+1 by omega,
     Nat.factorial_succ,Nat.factorial_succ (2*n),←ih]
   ring
abbrev Places (n : ℕ) := Fin n × Bool
abbrev Source (n : ℕ) (α : Type*) := {s : Finset α // s.card=2*n}
abbrev Orders {n : ℕ} {α : Type*} (s : Source n α) := Places n ≃ ↥s.val
abbrev Entry (n : ℕ) (α : Type*) := Σ s : Source n α, Orders s
variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
def flat (p : Entry n α) (i : Fin n) : α × α := ((p.2 (i,false)).val,(p.2 (i,true)).val)
abbrev Arrangement (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)
def arrange (e : Places n ↪ α) (p : Arrangement n) (i : Fin n) : α × α :=
 (e (p.1 i,p.2 i),e (p.1 i,!(p.2 i)))
theorem distinct_arrangements (e : Places n ↪ α) : Function.Injective (arrange e) := by
 rintro ⟨p,a⟩ ⟨q,b⟩ h
 have eqv (i : Fin n) : (p i,a i)=(q i,b i) := e.injective (congrArg Prod.fst (congrFun h i))
 have pp : p=q := Equiv.ext (fun i => congrArg Prod.fst (eqv i))
 have ab : a=b := funext (fun i => congrArg Prod.snd (eqv i))
 cases pp
 cases ab
 rfl
theorem arrangement_count (e : Places n ↪ α) :
 ((Finset.univ : Finset (Arrangement n)).map ⟨arrange e,distinct_arrangements e⟩).card =
 2^n*n.factorial := by
 classical
 simp [Arrangement,Fintype.card_perm,Nat.mul_comm]
theorem flat_injective : Function.Injective (flat (α:=α) (n:=n)) := by
 rintro ⟨s,e⟩ ⟨t,f⟩ h
 have eqv : ∀ i : Places n, (e i).val=(f i).val := by
  rintro ⟨i,b⟩
  cases b
  · exact congrArg Prod.fst (congrFun h i)
  · exact congrArg Prod.snd (congrFun h i)
 have st : s=t := by
  apply Subtype.ext
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi⟩:=e.surjective ⟨a,ha⟩
    have eq:=eqv i
    rw [hi] at eq
    change a=(f i).val at eq
    rw [eq]; exact (f i).property
  · intro ha
    obtain ⟨i,hi⟩:=f.surjective ⟨a,ha⟩
    have eq:=eqv i
    rw [hi] at eq
    change (e i).val=a at eq
    rw [←eq]; exact (e i).property
 subst t
 have ef : e=f := Equiv.ext (fun i => Subtype.ext (eqv i))
 subst f
 rfl
def weight (g : α × α → ℝ) (t : Fin n → α × α) := ∏ i, g (t i)
theorem orientation_weight (g : α × α → ℝ) (sym : ∀ a b, g (a,b)=g (b,a))
    (e : Places n ↪ α) (p : Arrangement n) :
 weight g (arrange e p)=∏ i : Fin n, g (e (i,false),e (i,true)) := by
 classical
 unfold weight arrange
 calc
  _ = ∏ i : Fin n, g (e (p.1 i,false),e (p.1 i,true)) := by
    apply Finset.prod_congr rfl
    intro i _
    cases p.2 i
    · rfl
    · exact sym _ _
  _ = _ := Equiv.prod_comp p.1 (fun i => g (e (i,false),e (i,true)))
theorem factorization (g : α × α → ℝ) :
 (∑ t : Fin n → α × α, weight g t ^2)=(∑ p, g p ^2)^n := by
 classical
 rw [Finset.sum_pow',Fintype.piFinset_univ]
 apply Finset.sum_congr rfl
 intro i _
 exact (Finset.prod_pow _ 2 _).symm
theorem subset_to_tuples (g : α × α → ℝ) :
 (∑ s : Source n α, ∑ e : Orders s, (weight g (flat ⟨s,e⟩))^2) ≤ (∑ p, g p^2)^n := by
 classical
 let emb : Entry n α ↪ (Fin n → α × α) := ⟨flat,flat_injective⟩
 rw [←factorization g,Finset.sum_sigma',Finset.univ_sigma_univ]
 change (∑ p : Entry n α,weight g (emb p)^2) ≤ _
 rw [←Finset.sum_map Finset.univ emb (fun p => weight g p^2)]
 exact Finset.sum_le_univ_sum_of_nonneg (fun p => sq_nonneg _)
theorem card_orders (s : Source n α) : Fintype.card (Orders s)=(2*n).factorial := by
 classical
 have hc : Fintype.card (Places n)=2*n := by simp [Places,Nat.mul_comm]
 have eq : Places n ≃ ↥s.val := Fintype.equivOfCardEq (by simpa [hc] using s.property.symm)
 rw [Fintype.card_equiv eq,hc]
-- Permutation-normalized Wick sum. For symmetric g, each unordered pairing occurs 2^n n! times.
def wick (g : α × α → ℝ) (s : Source n α) :=
 (pairCount n : ℝ)/((2*n).factorial : ℝ)*(∑ e : Orders s,weight g (flat ⟨s,e⟩))
theorem local_cauchy (g : α × α → ℝ) (s : Source n α) :
 wick g s ^2 ≤ ((pairCount n : ℝ)^2/((2*n).factorial : ℝ))*
 (∑ e : Orders s,weight g (flat ⟨s,e⟩)^2) := by
 classical
 let f : Orders s → ℝ := fun e => weight g (flat ⟨s,e⟩)
 have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Orders s)) (fun _ => (1:ℝ)) f
 simp [card_orders] at hc

 unfold wick
 change (((pairCount n : ℝ)/(2*n).factorial)*(∑ e, f e))^2 ≤ _
 rw [mul_pow]
 have hall := mul_le_mul_of_nonneg_left hc (sq_nonneg ((pairCount n : ℝ)/(2*n).factorial))
 convert hall using 1
 field_simp
 ring
theorem wick_sharp (g : α × α → ℝ) :
 (∑ s : Source n α, wick g s^2) ≤
 ((pairCount n : ℝ)^2/((2*n).factorial : ℝ))*(∑ p, g p^2)^n := by
 classical
 let a : ℝ := (pairCount n : ℝ)^2/((2*n).factorial : ℝ)
 have ha : 0≤a := by dsimp [a]; positivity
 calc
  _ ≤ ∑ s : Source n α, a*(∑ e : Orders s,weight g (flat ⟨s,e⟩)^2) :=
    Finset.sum_le_sum (fun s _ => local_cauchy g s)
  _ = a*(∑ s : Source n α, ∑ e : Orders s,weight g (flat ⟨s,e⟩)^2) := (Finset.mul_sum ..).symm
  _ ≤ _ := mul_le_mul_of_nonneg_left (subset_to_tuples g) ha
theorem wick_bound (g : α × α → ℝ) :
 (∑ s : Source n α, wick g s ^2) ≤ (∑ p, g p^2)^n := by
 classical
 let a : ℝ := (pairCount n : ℝ)^2/((2*n).factorial : ℝ)
 have hb : a≤1 := by
  dsimp [a]
  apply (div_le_one (by exact_mod_cast Nat.factorial_pos (2*n))).2
  exact_mod_cast square_count n
 exact (wick_sharp g).trans (mul_le_of_le_one_left (by positivity) hb)
theorem correlations (g : α × α → ℝ) (c : Source n α → ℝ)
    (lo : ∀ s, 0≤c s) (hi : ∀ s, c s≤wick g s) :
    (∑ s : Source n α, (c s)^2) ≤ (∑ p, g p^2)^n := by
 apply le_trans _ (wick_bound g)
 apply Finset.sum_le_sum
 intro s _
 exact pow_le_pow_left (lo s) (hi s) 2
end
end Wick99





