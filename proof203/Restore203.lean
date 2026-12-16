import Average203
namespace Restore203
open Average203 Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I]
def count (S : List I) (H : Finset I) :=
  (S.filter fun i => decide (i ∈ H)).length
def free (H s : Finset I) : ℝ := if Disjoint s H then 1 else 0

theorem avoid (S : List I) (H : Finset I) (u : ℝ) (s : Finset I) :
    avg S u (free H) s = (1-u)^count S H*free H s := by
  induction S generalizing s with
  | nil => simp [avg,count]
  | cons i S ih =>
    rw [avg,ih,ih]
    by_cases h : i∈H
    · have v : free H (insert i s)=0 := by simp [free,disjoint_insert_left,h]
      simp [count,h,v,pow_succ]
      ring
    · have v : free H (insert i s)=free H s := by simp [free,disjoint_insert_left,h]
      simp [count,h,v]
      ring

theorem no_hit (S : List I) (H : Finset I) (u : ℝ) :
    avg S u (free H) ∅ = (1-u)^count S H := by simp [avoid,free]

variable {E Ω : Type*}
def sieve : List E → (List E → ℝ) → List E → ℝ
  | [], f, s => f s
  | e::L, f, s => 2*sieve L f (e::s)-sieve L f s

def constraint (x : E → ℝ) (L : List E) := (L.map (fun e => (1+x e)/2)).prod
def obs (x : E → ℝ) (L : List E) := (L.map x).prod

theorem reconstruct (P : List E) (M : Finset Ω) (w : Ω → ℝ)
    (x : Ω → E → ℝ) (s : List E) :
    sieve P (fun L => ∑ i∈M,w i*constraint (x i) L) s =
    ∑ i∈M,w i*constraint (x i) s*obs (x i) P := by
  induction P generalizing s with
  | nil => simp [sieve,obs]
  | cons e L ih =>
    rw [sieve,ih,ih,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [constraint,obs,List.map_cons,List.prod_cons]
    ring

theorem stable (P : List E) (p q : List E → ℝ) (s : List E) (c : ℝ)
    (h : ∀ T : List E,T.length≤P.length+s.length → |p T-q T|≤c) :
    |sieve P p s-sieve P q s|≤3^P.length*c := by
  induction P generalizing s with
  | nil => simpa [sieve] using h s (by simp)
  | cons e L ih =>
    have a := abs_le.mp (ih (e::s) (fun T ht => h T (by simp at ht ⊢;omega)))
    have b := abs_le.mp (ih s (fun T ht => h T (by simp;omega)))
    rw [sieve,sieve,List.length_cons,pow_succ,abs_le]
    constructor <;> linarith only [a,b]

#print axioms avoid
#print axioms no_hit
#print axioms reconstruct
#print axioms stable
end
end Restore203
