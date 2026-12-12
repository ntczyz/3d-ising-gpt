import Fold152Bound
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152

/-- A site receives a dominating field H≥|u|. Bonds coincide in both systems. -/
inductive Term (I : Type*)
  | field (i : I) (H u : ℝ) (positive : 0≤H+u) (negative : 0≤H-u)
  | edge (i j : I) (J : ℝ) (ferro : 0≤J)

variable {I E : Type*} [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E]
local notation "S" => Finset I
namespace Term

def sites : Term I → S
  | field i _ _ _ _ => {i}
  | edge i j _ _ => {i,j}

def base (first : Bool) : Term I → S → ℝ
  | field i H u _ _ => bond (if first then H else u) (spin i)
  | edge i j J _ => bond J (fun x => spin i x*spin j x)

def copy (same : Bool) : Term I → S → ℝ
  | field i H u _ _ => bond (if same then H+u else H-u) (spin i)
  | edge i j J _ => bond (J+J) (fun x => spin i x*spin j x)

theorem base_pos (s : Bool) (t : Term I) (x : S) : 0<base s t x := by
  cases t <;> exact Real.exp_pos _

theorem copy_good (s : Bool) (t : Term I) : Good (copy s t) := by
  cases t with
  | field i H u p q => cases s
                       · exact Good.single q i
                       · exact Good.single p i
  | edge i j J p => exact Good.pair (add_nonneg p p) i j

theorem copy_local (s : Bool) (t : Term I) : LocalTo t.sites (copy s t) := by
  intro x y e
  cases t with
  | field i H u p q =>
    have a := e i (by simp [sites])
    simp [copy,bond,spin,a]
  | edge i j J p =>
    have a := e i (by simp [sites])
    have b := e j (by simp [sites])
    simp [copy,bond,spin,a,b]

theorem product (t : Term I) (P x : S) :
    base true t x*base false t (flip Pᶜ x) =
      (if t.sites⊆P then copy true t x else 1) *
      (if t.sites⊆Pᶜ then copy false t x else 1) := by
  have f (i : I) : spin i (flip Pᶜ x)=(if i∈P then spin i x else -spin i x) := by
    rw [(spin_char i).mult]
    by_cases e : i∈P <;> by_cases d : i∈x <;> simp [spin,d,e]
  cases t with
  | field i H u p q =>
    by_cases e : i∈P <;> simp [base,copy,sites,bond,f,e,←Real.exp_add] <;>
      congr 1 <;> ring
  | edge i j J p =>
    have two (Q : S) : ({i,j} : S) ⊆ Q ↔ i∈Q ∧ j∈Q := by simp [insert_subset_iff]
    by_cases e : i∈P <;> by_cases d : j∈P <;>
      simp [base,copy,sites,bond,f,two,e,d,←Real.exp_add] <;> congr 1 <;> ring

end Term

def system (t : E → Term I) (s : Bool) := block (fun e => (t e).base s) univ
def part (t : E → Term I) (s : Bool) :=
  onSet (fun e => (t e).copy s) (fun e => (t e).sites)

theorem ising_split (t : E → Term I) :
    Split (system t true) (system t false) (part t true) (fun P => part t false Pᶜ) := by
  have p (s : Bool) (x : S) : 0<system t s x :=
    prod_pos (fun e _ => Term.base_pos s (t e) x)
  have c (s : Bool) (P : S) : Good (part t s P) :=
    Good.block (fun e => Term.copy_good s (t e)) _
  refine ⟨p true,p false,local_onSet (fun e => Term.copy_local true (t e)),
    fun P => local_onSet (fun e => Term.copy_local false (t e)) Pᶜ,
    fun P => (c true P).pos,fun P => (c false Pᶜ).pos,?_⟩
  intro P x
  simp only [system,part,onSet,enabled,block,prod_filter,←prod_mul_distrib]
  exact prod_congr rfl (fun e _ => Term.product (t e) P x)

theorem ising_even (t : E → Term I) (A : S) (evenA : chi A univ=1) :
    0≤mean (system t true) (chi A)-mean (system t false) (chi A) ∧
    mean (system t true) (chi A)-mean (system t false) (chi A) ≤
      ((∑ i∈A,mean (system t true) (spin i))^2-
       (∑ i∈A,mean (system t false) (spin i))^2)/2 := by
  rw [←mean_mag,←mean_mag]
  exact combined (fun e => Term.copy_good true (t e)) (fun e => Term.copy_good false (t e))
    (ising_split t) A evenA

theorem ising_even_simple (t : E → Term I) (A : S) (evenA : Even A.card) :
    0≤mean (system t true) (chi A)-mean (system t false) (chi A) ∧
    mean (system t true) (chi A)-mean (system t false) (chi A) ≤
      (∑ i∈A,mean (system t true) (spin i))^2/2 := by
  have p : chi A univ=1 := by
    simp only [chi,spin,mem_univ,if_true,prod_const]
    exact evenA.neg_one_pow
  obtain ⟨u,v⟩ := ising_even t A p
  exact ⟨u,le_trans v (by linarith only [sq_nonneg (∑ i∈A,mean (system t false) (spin i))])⟩

#print axioms Term.product
#print axioms ising_split
#print axioms ising_even
#print axioms ising_even_simple
end Fold152
