import Words158
open Finset
open scoped BigOperators
noncomputable section
namespace Words159
variable {X : Type*} [Fintype X]

def Legal (l : List ℝ) := ∀ r ∈ l,0<r
def cost : List ℝ → ℝ
  | [] => 1
  | r::l => (1+r)*cost l
def val : List ℝ → ℝ → ℝ
  | [],x => x
  | r::l,x => val l x * ((1+r)*x/(1+r*x))
def stat (l : List ℝ) (v : X → ℝ) := ∑ i,val l (v i)
def signal (v : X → ℝ) (a : ℝ) := ∑ i,v i/(1+a*v i)

def table (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [],a => f a
  | r::l,a => (1+r)*(table f l a-table f l r)/(r-a)

theorem kernel_step {x a r : ℝ} (xp : 0≤x) (ap : 0≤a) (rp : 0<r) (n : r≠a)
    (l : List ℝ) :
    (1+r)*(val l x/(1+a*x)-val l x/(1+r*x))/(r-a)=val (r::l) x/(1+a*x) := by
  have k := sub_ne_zero.mpr n
  rw [val]
  field_simp
  ring

theorem samples (v : X → ℝ) (nn : ∀ i,0≤v i) (l : List ℝ) (ok : Legal l)
    (d : l.Nodup) (a : ℝ) (ap : 0≤a) (new : a∉l) :
    table (signal v) l a=∑ i,val l (v i)/(1+a*v i) := by
  induction l generalizing a with
  | nil => rfl
  | cons r l ih =>
    have rp := ok r (List.mem_cons_self _ _)
    have o : Legal l := fun s h => ok s (List.mem_cons_of_mem _ h)
    obtain ⟨e,h⟩ := List.nodup_cons.mp d
    simp only [List.mem_cons,not_or] at new
    rw [table,ih o h a ap new.2,ih o h r rp.le e,←sum_sub_distrib,mul_sum,sum_div]
    exact sum_congr rfl (fun i _ => kernel_step (nn i) ap rp (Ne.symm new.1) _)

theorem at_zero (v : X → ℝ) (nn : ∀ i,0≤v i) (l : List ℝ) (ok : Legal l)
    (d : l.Nodup) : table (signal v) l 0=stat l v := by
  have z : (0:ℝ)∉l := fun e => (ok 0 e).false
  simp [samples v nn l ok d 0 le_rfl z,stat]

theorem positive {l : List ℝ} (ok : Legal l) {x : ℝ} (xp : 0<x) : 0<val l x := by
  induction l with
  | nil => exact xp
  | cons r l ih =>
    have rp := ok r (List.mem_cons_self _ _)
    rw [val]
    exact mul_pos (ih (fun s h => ok s (List.mem_cons_of_mem _ h))) (by positivity)

theorem nonneg {l : List ℝ} (ok : Legal l) {x : ℝ} (xp : 0≤x) : 0≤val l x := by
  rcases xp.eq_or_lt with h|h
  · subst x
    cases l <;> simp [val]
  exact (positive ok h).le

theorem cost_pos {l : List ℝ} (ok : Legal l) : 0<cost l := by
  induction l with
  | nil => exact one_pos
  | cons r l ih =>
    rw [cost]
    exact mul_pos (add_pos one_pos (ok r (List.mem_cons_self _ _)))
      (ih (fun s h => ok s (List.mem_cons_of_mem _ h)))

theorem low {l : List ℝ} (ok : Legal l) {x : ℝ} (xp : 0≤x) (x1 : x≤1) :
    val l x≤x := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    have rp := ok r (List.mem_cons_self _ _)
    have o : Legal l := fun s h => ok s (List.mem_cons_of_mem _ h)
    have p : (1+r)*x/(1+r*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [val]
    exact (mul_le_of_le_one_right (nonneg o xp) p).trans (ih o)

theorem high {l : List ℝ} (ok : Legal l) {x : ℝ} (x1 : 1≤x) :
    x≤val l x := by
  have xp := zero_lt_one.trans_le x1
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    have rp := ok r (List.mem_cons_self _ _)
    have o : Legal l := fun s h => ok s (List.mem_cons_of_mem _ h)
    have p : 1≤(1+r)*x/(1+r*x) := (one_le_div (by positivity)).mpr (by linarith)
    rw [val]
    exact (ih o).trans (le_mul_of_one_le_right (nonneg o xp.le) p)

theorem power_bound {l : List ℝ} (ok : Legal l) {x : ℝ} (xp : 0≤x) :
    val l x≤cost l*x^(l.length+1) := by
  induction l with
  | nil => simp [val,cost]
  | cons r l ih =>
    have rp := ok r (List.mem_cons_self _ _)
    have o : Legal l := fun s h => ok s (List.mem_cons_of_mem _ h)
    rw [val,cost,List.length_cons,pow_succ _ (l.length+1)]
    have d : (1+r)*x/(1+r*x)≤(1+r)*x :=
      div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
    convert mul_le_mul (ih o) d (by positivity) (mul_nonneg (cost_pos o).le
      (pow_nonneg xp _)) using 1
    ring

#print axioms at_zero
#print axioms low
#print axioms high
#print axioms power_bound
end Words159
