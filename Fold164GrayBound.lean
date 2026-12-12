import Fold164GrayLoad
open Fold160 Classical
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

def net (L : ℝ) (x y z : Load) :=
  (x.1+y.1+z.1)*L^2 - (L-x.2)*(L-y.2)*(L-z.2)

def retained (a : List (Fin n)) (u : Option (Fin n)) :=
  if a=[] then (load a u).1 else (0:ℝ)

theorem retain_le (a : List (Fin n)) (u : Option (Fin n)) :
    retained a u ≤ (load a u).1 := by
  rw [retained]
  split
  · exact le_rfl
  · exact (limits a u).1

theorem debit (a b c : List (Fin n)) (i j k : Option (Fin n)) (e : a≠[]) :
    (retained a i + retained b j + retained c k)*(side n)^2 ≤
      net (side n) (load a i) (load b j) (load c k) := by
  have t := limits a i
  have p := limits b j
  have q := limits c k
  have f := filled a e i
  have d := mul_le_mul (sub_le_self (side n) p.2.1) (sub_le_self (side n) q.2.1)
    (sub_nonneg.mpr q.2.2) (show 0 ≤ side n by unfold side; positivity)
  have u := mul_le_mul_of_nonneg_left d t.1
  have v := mul_le_mul_of_nonneg_right (add_le_add (retain_le b j) (retain_le c k))
    (sq_nonneg (side n))
  rw [net,show side n-(load a i).2=(load a i).1 by linarith,retained,if_neg e]
  linarith only [u,v]

theorem debit_any (a b c : List (Fin n)) (i j k : Option (Fin n))
    (e : 0 < a.length+b.length+c.length) :
    (retained a i + retained b j + retained c k)*(side n)^2 ≤
      net (side n) (load a i) (load b j) (load c k) := by
  by_cases p : a=[]
  · by_cases q : b=[]
    · have t : c ≠ [] := by intro h; simp [p,q,h] at e
      have w := debit c a b k i j t
      unfold net at w ⊢
      linarith only [w]
    · have w := debit b c a j k i q
      unfold net at w ⊢
      linarith only [w]
  exact debit a b c i j k p

theorem floor_part (a : List (Fin n)) :
    (1-(a.length:ℝ))*(side n-1) ≤ retained a none := by
  have w : 0 ≤ side n-1 :=
    by unfold side; exact sub_nonneg.mpr (one_le_pow_of_one_le (by norm_num) _)
  cases a with
  | nil => simp [retained,fresh]
  | cons h l =>
    simp only [retained,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [if_neg (by simp)]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp) w

def charge (a b c : List (Fin n)) (h : Fin n) :=
  net (side n) (load a (some h)) (load b none) (load c none)

theorem lower_charge (a b c : List (Fin n)) (h : Fin n)
    (e : 0 < a.length+b.length+c.length) :
    0 ≤ charge a b c h ∧
    ((3-(a.length:ℝ)-b.length-c.length)*(side n-1)-1)*(side n)^2 ≤ charge a b c h := by
  have z := debit_any a b c (some h) none none e
  have q : retained a none - 1 ≤ retained a (some h) := by
    by_cases r : a=[]
    · simp [r,retained,first_axis,fresh]; linarith
    · simp [retained,r]
  constructor
  · have r (l : List (Fin n)) (i : Option (Fin n)) : 0 ≤ retained l i := by
      rw [retained]; split
      · exact (limits l i).1
      · exact le_rfl
    exact le_trans (mul_nonneg (add_nonneg (add_nonneg (r ..) (r ..)) (r ..)) (sq_nonneg _)) z
  · apply le_trans _ z
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [q,floor_part a,floor_part b,floor_part c]

#print axioms lower_charge
end Fold164.Gray
