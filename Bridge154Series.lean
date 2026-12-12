import Bridge154Clock
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank
open Pauli149 (Mat plus T)
noncomputable section
namespace Bridge154
variable {I J β : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Fintype β] [DecidableEq β]
local notation "U" => Config I
local notation "W" => Config J

theorem law_join (M : Mat I) (z : ℝ) (a p : List U) :
    law M z (a++plus::p) = law M z (a++[plus])*law M z p := by
  have h : (a++plus::p).length = (a++[plus]).length+p.length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  unfold law
  rw [h,pow_add,product_join,product_join,productPath]
  ring

theorem walk_join (C : U → Sq β) (a p : List U) :
    walk C (a++plus::p) = walk C (a++[plus]) * walk C p := by
  rw [←walk_append,List.append_assoc,List.singleton_append]

theorem register_power (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (C : U → Sq β) (k : ℕ) :
    register M z R l C ^ k =
      ∑ p ∈ pack plus (words R l) k, law M z p • walk C p := by
  induction k with
  | zero => simp [pack,law,productPath,walk]
  | succ k ih =>
    rw [pow_succ',ih,pack,via,sum_image]
    · rw [sum_product,register,Finset.sum_mul]
      apply sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro p _
      rw [law_join M z a p,walk_join C a p,smul_mul_assoc,mul_smul_comm,smul_smul]
    · intro u hu v hv eq
      have h := avoid_one (word_bound R l u.1 (mem_product.mp hu).1).2.2
      have g := avoid_one (word_bound R l v.1 (mem_product.mp hv).1).2.2
      obtain ⟨a,_,b⟩ := split_first (x:=plus) (y:=plus) h g (by simp) (by simp) eq
      exact Prod.ext a b

def sumStarts (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (n : ℕ) (f : ℕ → U → ℝ) :=
  ∑ a ∈ words R l, ∑ q ∈ pack plus (words R l) n,
    law M z (a++[plus]) * law M z q * starts n f (a++[plus]) q

def extract (n : ℕ) (A : Sq (Clock n)) := (A * entered n * A^n) none (doneAt n)

theorem full_mark (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (n : ℕ) (f : ℕ → U → ℝ) :
    sumStarts M z R l n f = extract n (register M z R l (tick n f)) := by
  rw [extract,register_power,register,Finset.sum_mul,Finset.sum_mul,Matrix.sum_apply]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum,Matrix.sum_apply]
  apply sum_congr rfl
  intro q _
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,read_starts,mul_assoc]

def rightLayer (I : Type*) (f : ℕ → W → ℝ) (r : ℕ) (x : Config (I⊕J)) := f r (x ∘ Sum.inr)

theorem physical_mark (R : ℕ) (u : List I) (all : ∀ i,i∈u) (nd : u.Nodup)
    (w : List J) (t q z : ℝ) (hq : 0<q) (G : Finset (J × J)) (n : ℕ)
    (f : ℕ → W → ℝ) :
    sumStarts (T t q (Bridge153.union ∅ G)) z R (Bridge153.order u w) n (rightLayer I f) =
    extract n (target R u.length t (T t q G) z w (tick n f)) := by
  rw [full_mark,←transfer R u all nd w t q z hq G]
  rfl

#print axioms register_power
#print axioms full_mark
#print axioms physical_mark
end Bridge154
