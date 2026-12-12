import Local167Scan
open Finset
open scoped BigOperators
namespace Local167

def dom (f : Line) (i : ℕ) := if i=0 then f 0 else f i-f 0
def cod (n : ℕ) (f : Line) (i : ℕ) := if i=0 then P f n else P f i
def active (f : Line) (i : ℕ) := if i=0 then (0:B) else f i
def agrees (n : ℕ) (f g : Line) := ∀ i,i<n → f i=g i

theorem total (n : ℕ) (f : Line) : P (D n f) n=0 := by
  cases n with
  | zero => simp [P]
  | succ n =>
    rw [P,sum_range_succ,←P,origin _ _ (Nat.lt_succ_self n),D,if_neg (by omega)]
    abel

theorem diag_D (n : ℕ) (f : Line) :
    agrees n (cod n (D n f)) (active (dom f)) := by
  intro i h
  by_cases w : i=0
  · simp [w,cod,total,active]
  · simp [w,cod,dom,active,origin n f h]

theorem diag_P (n : ℕ) (f : Line) :
    agrees n (dom (P f)) (active (cod n f)) := by
  intro i _
  by_cases w : i=0 <;> simp [w,cod,dom,P,active]

theorem dom_inj (n : ℕ) (f g : Line) (e : agrees n (dom f) (dom g)) :
    agrees n f g := by
  intro i h
  have z : f 0=g 0 := by simpa [dom] using e 0 (by omega)
  by_cases w : i=0
  · rw [w,z]
  · simpa [dom,w,z] using e i h

theorem cod_inj (n : ℕ) (f g : Line) (e : agrees n (cod n f) (cod n g)) :
    agrees n f g := by
  intro i h
  have z (j : ℕ) (u : j≤n) : P f j=P g j := by
    by_cases a : j=n
    · subst j; simpa [cod] using e 0 (by omega)
    by_cases b : j=0
    · simp [P,b]
    simpa [cod,b] using e j (by omega)
  have t := z (i+1) h
  rw [P,P,sum_range_succ,sum_range_succ,←P,←P,z i h.le] at t
  exact add_left_cancel t

#print axioms diag_D
#print axioms diag_P
#print axioms dom_inj
#print axioms cod_inj
end Local167
