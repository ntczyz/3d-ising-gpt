import Fold152Lattice
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I : Type*} [DecidableEq I]
local notation "S" => Finset I

def flip (x y : S) := (x\y) ∪ (y\x)
def spin (i : I) (x : S) : ℝ := if i∈x then -1 else 1
def chi (A x : S) := ∏ i ∈ A, spin i x

theorem twice (x : S) : Function.Involutive (flip x) := by
  intro y
  ext i
  by_cases hx : i∈x <;> by_cases hy : i∈y <;> simp [flip,hx,hy]

structure Character (f : S → ℝ) : Prop where
  sign : ∀ x, f x=1 ∨ f x= -1
  mult : ∀ x y, f (flip x y)=f x*f y

theorem spin_char (i : I) : Character (spin i) := by
  constructor
  · intro x
    by_cases e : i∈x <;> simp [spin,e]
  intro x y
  by_cases e : i∈x <;> by_cases d : i∈y <;> simp [flip,spin,e,d]

theorem unit_char : Character (fun _ : S => (1:ℝ)) :=
  ⟨fun _ => Or.inl rfl,fun _ _ => (one_mul _).symm⟩

theorem Character.mul {f g : S → ℝ} (hf : Character f) (hg : Character g) :
    Character (fun x => f x*g x) := by
  constructor
  · intro x
    rcases hf.sign x with e|e <;> rcases hg.sign x with d|d <;> simp [e,d]
  intro x y
  rw [hf.mult,hg.mult]
  ring

theorem chi_char (A : S) : Character (chi A) := by
  induction A using Finset.induction_on with
  | empty => simpa [chi] using (unit_char (I:=I))
  | @insert i A hi ih =>
    rw [show chi (insert i A)=(fun x => spin i x*chi A x) by funext x; simp [chi,hi]]
    exact (spin_char i).mul ih

inductive Cone : (S → ℝ) → Prop
  | atom {f} : Character f → Cone f
  | add {f g} : Cone f → Cone g → Cone (fun x => f x+g x)
  | scale {f} (c : ℝ) : 0≤c → Cone f → Cone (fun x => c*f x)

theorem Cone.const (r : ℝ) (hr : 0≤r) : Cone (fun _ : S => r) := by
  simpa using Cone.scale r hr (Cone.atom (unit_char (I:=I)))

theorem Cone.mul_atom {f g : S → ℝ} (hf : Cone f) (hg : Character g) :
    Cone (fun x => f x*g x) := by
  induction hf with
  | atom e => exact Cone.atom (e.mul hg)
  | add _ _ ih jh => simp only [add_mul]; exact Cone.add ih jh
  | scale c hc _ ih => simp only [mul_assoc]; exact Cone.scale c hc ih

theorem Cone.mul {f g : S → ℝ} (hf : Cone f) (hg : Cone g) :
    Cone (fun x => f x*g x) := by
  induction hg with
  | atom e => exact hf.mul_atom e
  | add _ _ ih jh => simp only [mul_add]; exact Cone.add ih jh
  | scale c hc _ ih =>
    simp only [mul_left_comm _ c]
    exact Cone.scale c hc ih

theorem Cone.prod {B : Type*} (E : Finset B) (w : B → S → ℝ)
    (p : ∀ i, Cone (w i)) : Cone (fun x => ∏ i∈E,w i x) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp; exact Cone.atom unit_char
  | @insert i E hi ih =>
    simp only [prod_insert hi]
    exact (p i).mul ih

variable [Fintype I]

theorem shift_sum (p : S) (f : S → ℝ) : (∑ x, f (flip p x))=∑ x,f x :=
  Equiv.sum_comp (Equiv.ofBijective _ (twice p).bijective) _

theorem Cone.total_nonneg {f : S → ℝ} (p : Cone f) : 0≤∑ x,f x := by
  induction p with
  | @atom u e =>
    by_cases pos : ∀ x, 0 ≤ u x
    · exact sum_nonneg (fun i _ => pos i)
    push_neg at pos
    obtain ⟨x,hx⟩ := pos
    have neg := (e.sign x).resolve_left (by intro h; rw [h] at hx; linarith)
    have h := shift_sum x u
    simp only [e.mult,neg,neg_one_mul,sum_neg_distrib] at h
    linarith
  | add _ _ ih jh => rw [sum_add_distrib]; exact add_nonneg ih jh
  | scale c hc _ ih => rw [←mul_sum]; exact mul_nonneg hc ih

structure Ferro (W : S → ℝ) : Prop where
  pos : ∀ x, 0 < W x
  plain : Cone W
  twice : ∀ p, Cone (fun x => W x*W (flip p x))

variable {W f g : Finset I → ℝ}

theorem Ferro.first (hw : Ferro W) (hf : Cone f) : 0≤moment W f :=
  (hw.plain.mul hf).total_nonneg

theorem Ferro.second_atom (hw : Ferro W) (hf : Character f) (hg : Character g) :
    moment W f * moment W g ≤ moment W (fun x => f x*g x) * Z W := by
  let D := fun x y => W x*W y*((f x-f y)*(g x-g y))
  have same (p : S) : 0 ≤ ∑ x, D x (flip p x) := by
    have af : 0≤1-f p := by rcases hf.sign p with e|e <;> linarith
    have ag : 0≤1-g p := by rcases hg.sign p with e|e <;> linarith
    have pp := ((hw.twice p).mul_atom (hf.mul hg)).total_nonneg
    refine le_trans (mul_nonneg (mul_nonneg af ag) pp) (le_of_eq ?_)
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only [D]
    rw [hf.mult,hg.mult]
    ring
  have nonneg : 0≤∑ x,∑ y,D x y := by
    have h := sum_nonneg (s:=univ) (fun p _ => same p)
    rw [sum_comm] at h
    have e (x : S) : (∑ p,D x (flip p x))=∑ y,D x y := by
      have g (p : S) : flip p x=flip x p := union_comm _ _
      simp only [g]
      exact shift_sum x (D x)
    simpa only [e] using h
  have id (x y : S) :
      D x y = (W x*(f x*g x))*W y+W x*(W y*(f y*g y))
              -(W x*f x)*(W y*g y)-(W x*g x)*(W y*f y) := by
    dsimp only [D]
    ring
  simp only [id,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul] at nonneg
  unfold moment Z
  linarith only [nonneg]

theorem Ferro.second (hw : Ferro W) (hf : Cone f) (hg : Cone g) :
    moment W f * moment W g ≤ moment W (fun x => f x*g x) * Z W := by
  induction hf with
  | atom e =>
    induction hg with
    | atom d => exact hw.second_atom e d
    | add _ _ ih jh =>
      simp only [moment,mul_add,sum_add_distrib] at *
      linarith only [ih,jh]
    | scale c hc _ ih =>
      simp only [moment,mul_left_comm _ c,←mul_sum] at *
      linarith only [mul_le_mul_of_nonneg_left ih hc]
  | add _ _ ih jh =>
    simp only [moment,add_mul,mul_add,sum_add_distrib] at *
    linarith only [ih,jh]
  | scale c hc _ ih =>
    simp only [moment,mul_assoc,mul_left_comm _ c,←mul_sum] at *
    linarith only [mul_le_mul_of_nonneg_left ih hc]

#print axioms chi_char
#print axioms Cone.total_nonneg
#print axioms Ferro.first
#print axioms Ferro.second
end Fold152

