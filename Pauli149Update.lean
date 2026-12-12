import Pauli149H

open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def conj (t : ℝ) (E : Finset (I × I)) (n : ℕ) (S : Finset I) (F : Config I) : Mat I :=
    back t E ^ n * word S F * forward t E ^ n

theorem next_conj (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (n : ℕ) (S : Finset I) (F : Config I) :
    conj t E (n+1) S F =
      ∑ G ∈ S.powerset, ∑ A ∈ (cut (turn F G) E).powerset,
        (verticalWeight t S G * horizontalWeight t (cut (turn F G) E) A) •
          conj t E n (fire S A.toList) (turn F G) := by
  unfold conj
  rw [pow_succ, pow_succ' (forward _ _), mul_assoc (back _ _ ^ n),
      ← mul_assoc _ (forward _ _) (forward _ _ ^ n),
      mul_assoc (back _ _ ^ n), step t ht lt]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

def act (x : Config I) (η : Config I → ℝ) (M : Mat I) := ∑ y, M x y * η y

theorem act_sum {α : Type*} (x : Config I) (η : Config I → ℝ)
    (Q : Finset α) (f : α → Mat I) :
    act x η (∑ i ∈ Q, f i) = ∑ i ∈ Q, act x η (f i) := by
  simp only [act,Matrix.sum_apply,sum_mul]
  rw [sum_comm]

theorem act_smul (x : Config I) (η : Config I → ℝ) (a : ℝ) (M : Mat I) :
    act x η (a • M) = a * act x η M := by
  simp only [act,Matrix.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

def amp (t : ℝ) (E : Finset (I × I)) (x : Config I) (η : Config I → ℝ)
    (n : ℕ) (S : Finset I) (F : Config I) :=
    chi S x * act x η (conj t E n S F)

theorem chi_sq (S : Finset I) (x : Config I) : chi S x ^ 2 = 1 := by
  rw [chi,color,←prod_pow]
  simp only [spin_sq, prod_const_one]

theorem start (t : ℝ) (E : Finset (I × I)) (x : Config I) (η : Config I → ℝ)
    (S : Finset I) (F : Config I) :
    amp t E x η 0 S F = η (Tile148.flip F x) := by
  simp [amp,act,conj,word,←mul_assoc,←sq,chi_sq]

def charge (t : ℝ) (C A : Finset (I × I)) :=
  Witness148.unused t ^ (C \ A).card * Witness148.edge t^A.card

theorem positive_pair (t : ℝ) (C A : Finset (I × I)) (S : Finset I)
    (x : Config I) (h : ∀ e ∈ A, pair x e = -1) :
    chi S x * horizontalWeight t C A = charge t C A * chi (fire S A.toList) x := by
  rw [chi_set,prod_congr rfl h,prod_const,horizontalWeight,charge]
  rw [show -Witness148.edge t=(-1)*Witness148.edge t by ring,mul_pow]
  ring

-- Checkerboard orientation is only required on cuts actually reachable.
def oriented (E : Finset (I × I)) (x : Config I) (S : Finset I) (F : Config I) :=
  ∀ G ∈ S.powerset, ∀ e ∈ cut (turn F G) E, pair x e = -1

theorem update (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (x : Config I) (η : Config I → ℝ) (n : ℕ) (S : Finset I) (F : Config I)
    (ok : oriented E x S F) :
    amp t E x η (n+1) S F =
      ∑ G ∈ S.powerset, ∑ A ∈ (cut (turn F G) E).powerset,
        (verticalWeight t S G * charge t (cut (turn F G) E) A) *
        amp t E x η n (fire S A.toList) (turn F G) := by
  unfold amp
  rw [next_conj t ht lt]
  simp only [act_sum,mul_sum,act_smul]
  apply sum_congr rfl
  intro G hG
  apply sum_congr rfl
  intro A hA
  have h := positive_pair t (cut (turn F G) E) A S x
    (fun e he => ok G hG e (mem_powerset.mp hA he))
  rw [←mul_assoc, mul_left_comm (chi S x), h]
  ring

def ready (E : Finset (I × I)) (x : Config I) : ℕ → Finset I → Config I → Prop
  | 0, _, _ => True
  | n+1, S, F => oriented E x S F ∧ ∀ G ∈ S.powerset,
    ∀ A ∈ (cut (turn F G) E).powerset, ready E x n (fire S A.toList) (turn F G)

theorem weight_pos (t : ℝ) (ht : 0<t) (lt : t<1) (S G : Finset I)
    (C A : Finset (I × I)) :
    0 < verticalWeight t S G * charge t C A := by
  obtain ⟨hs,hb,hc,hd,_⟩ := Witness148.factors t ht lt
  unfold verticalWeight charge
  positivity

theorem amp_nonneg (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (x : Config I) (η : Config I → ℝ) (hη : ∀ y, 0 ≤ η y) (n : ℕ)
    (S : Finset I) (F : Config I) (ok : ready E x n S F) :
    0 ≤ amp t E x η n S F := by
  induction n generalizing S F with
  | zero => rw [start]; exact hη _
  | succ n ih =>
    rw [ready] at ok
    rw [update t ht lt E x η n S F ok.1]
    exact sum_nonneg (fun G hg => sum_nonneg (fun A ha =>
      mul_nonneg (weight_pos _ ht lt _ _ _ _).le (ih _ _ (ok.2 G hg A ha))))

#print axioms next_conj
#print axioms start
#print axioms positive_pair
#print axioms update
#print axioms amp_nonneg
end
end Pauli149
