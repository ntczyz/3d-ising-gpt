import Half209
import Mathlib.Tactic.LinearCombination
namespace Return209

abbrev Triple := ℕ × ℕ × ℕ
def allT : List Triple := [
  (0,1,2),
  (0,1,3),
  (0,2,3),
  (1,2,3),
  (0,2,4),
  (1,2,4),
  (0,2,5),
  (1,2,5),
  (0,3,4),
  (1,3,4),
  (0,3,5),
  (1,3,5),
  (0,4,5),
  (1,4,5),
  (2,4,5),
  (3,4,5),
  (0,1,4),
  (0,1,5),
  (2,3,4),
  (2,3,5)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem cover : ∀ i j k : Fin 6, i<j → j<k → (i.val,j.val,k.val) ∈ allT := by
  decide

def straight (t : Triple) : Bool :=
  t.1 / 2 == t.2.1 / 2 || t.2.1 / 2 == t.2.2 / 2

theorem counts : allT.Nodup ∧ allT.length=20 ∧ (allT.filter straight).length=12 ∧
    (allT.filter (fun t => !straight t)).length=8 := by decide

def swapPair (k i : ℕ) : ℕ := if i=k then k+1 else if i=k+1 then k else i
def flip (k : ℕ) (t : Triple) : Triple :=
  (swapPair k t.1,swapPair k t.2.1,swapPair k t.2.2)

variable {R : Type} [CommRing R]

theorem sum_by_shape (f : Triple → R) (a b : R)
    (hf : ∀ t ∈ allT, f t = if straight t then a else b) :
    (allT.map f).sum = 12*a+8*b := by
  have eq : allT.map f = allT.map (fun t => if straight t then a else b) :=
    by
      suffices w : ∀ l : List Triple, (∀ t ∈ l, f t = if straight t then a else b) →
          l.map f = l.map (fun t => if straight t then a else b) from w _ hf
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons t l ih =>
        intro hh
        rw [List.map_cons,List.map_cons,hh t (by simp),
          ih (fun u h => hh u (List.mem_cons_of_mem _ h))]
  rw [eq]
  norm_num [allT,straight,List.sum_cons]
  ring

/-- Opposite directions are (0,1), (2,3), (4,5). The last pair
    is longitudinal. Neither reflection is used on a triple whose
    two reflected members would need reordering. -/
theorem fold_triples (h : (2:R)=0) (f : Triple → R)
    (ha : ∀ t, f (flip 0 t)=f t) (hc : ∀ t, f (flip 2 t)=f t) :
    (allT.map f).sum=f (0,1,4)+f (0,1,5)+f (2,3,4)+f (2,3,5) := by
  have e0 : f (0,1,3) = f (0,1,2) := hc (0,1,2)
  have e1 : f (1,2,3) = f (0,2,3) := ha (0,2,3)
  have e2 : f (1,2,4) = f (0,2,4) := ha (0,2,4)
  have e3 : f (1,2,5) = f (0,2,5) := ha (0,2,5)
  have e4 : f (1,3,4) = f (0,3,4) := ha (0,3,4)
  have e5 : f (1,3,5) = f (0,3,5) := ha (0,3,5)
  have e6 : f (1,4,5) = f (0,4,5) := ha (0,4,5)
  have e7 : f (3,4,5) = f (2,4,5) := hc (2,4,5)
  simp only [allT,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    e0,e1,e2,e3,e4,e5,e6,e7]
  have kill (x y : R) : x+(x+y)=y := by rw [←add_assoc,twice h,zero_add]
  simp only [kill]
  ring

/-- Sum over the fifteen matchings of six ordered tags. First mate
    tag 1 with 2,3,4,5,6 respectively and then pair the remaining four. -/
def wick (h x y p q r s t : R) :=
  h*(h*t+r*s+s*r)+x*(x*t+p*s+q*r)+y*(y*t+p*s+q*r)+
  p*(y*s+x*s+q*h)+q*(y*r+x*r+p*h)

theorem pair_wick (h2 : (2:R)=0) (h x y p q r s t : R) :
    wick h x y p q r s t=(h^2+x^2+y^2)*t := by
  unfold wick
  linear_combination (h*p*q + h*r*s + p*s*x + p*s*y + q*r*x + q*r*y) * h2

theorem crossed (h2 : (2:R)=0) (h x y p q r s t u v : R) :
    wick h x y p q r s t + wick h 0 0 u v r s t = (x^2+y^2)*t := by
  rw [pair_wick h2,pair_wick h2]
  linear_combination (h^2*t)*h2

#print axioms cover
#print axioms counts
#print axioms sum_by_shape
#print axioms fold_triples
#print axioms pair_wick
#print axioms crossed
end Return209
