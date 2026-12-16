import Mathlib.Algebra.BigOperators.Ring

namespace Contact210
variable {D R : Type} [AddCommGroup D] [DecidableEq D] [CommRing R]

/-- The displacement of each individual walk enters all displacement
    constraints at once. D can be a product of copies of the integers. -/
def coeff : List (List (D × R)) → D → R
  | [],target => if target=0 then 1 else 0
  | xs::ls,target =>
    (xs.map (fun p => p.2*coeff ls (target-p.1))).sum

def choices {A : Type} : List (List A) → List (List A)
  | [] => [[]]
  | xs::ls => xs.bind (fun p => (choices ls).map (List.cons p))

def admissible (target : D) (l : List (D × R)) : R :=
  if target=(l.map Prod.fst).sum then (l.map Prod.snd).prod else 0

theorem prepend (d : D) (p : D × R) (l : List (D × R)) :
    admissible d (p::l)=p.2*admissible (d-p.1) l := by
  simp only [admissible,List.map_cons,List.sum_cons,List.prod_cons]
  have eq : d=p.1+(l.map Prod.fst).sum ↔ d-p.1=(l.map Prod.fst).sum := by
    rw [sub_eq_iff_eq_add,add_comm (l.map Prod.fst).sum]
  by_cases h : d=p.1+(l.map Prod.fst).sum
  · rw [if_pos h,if_pos (eq.mp h)]
  · rw [if_neg h,if_neg (mt eq.mpr h),mul_zero]

theorem expand (d : D) (xs : List (D × R)) (l : List (List (D × R))) :
    ((xs.bind (fun p => l.map (List.cons p))).map (admissible d)).sum =
      (xs.map (fun p => p.2*(l.map (admissible (d-p.1))).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.cons_bind,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [List.map_map]
    simp only [Function.comp_def,prepend]
    exact List.sum_map_mul_left l (admissible (d-p.1)) p.2

theorem constrained (d : D) (L : List (List (D × R))) :
    coeff L d = ((choices L).map (admissible d)).sum := by
  induction L generalizing d with
  | nil => simp [coeff,choices,admissible]
  | cons xs L ih =>
    rw [choices,expand,coeff]
    simp only [ih]

/-- Expanding one negative test requires only the unrestricted
    assignment and the same assignment with a positive equality. -/
theorem reject (d x : D) (w : R) :
    (if d≠x then w else 0) = w-(if d=x then w else 0) := by
  by_cases h : d=x <;> simp [h]

#print axioms prepend
#print axioms expand
#print axioms constrained
#print axioms reject
end Contact210
