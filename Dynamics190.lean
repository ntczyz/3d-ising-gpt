import Fast190
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! On any graph with finite neighbourhoods, finite batches of updates
are prepended to the history starting from all plus. The batches and
the set of sites can be arbitrary. No thermodynamic limit is assumed. -/
namespace Dynamics190
open Flip190 Order190 Fast190 Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]
local notation "Ω" => V → Bool

def topSpin : Ω := fun _ => true
def reverseSpin (σ : Ω) : Ω := fun i => !σ i
def parity (A : Finset V) (σ : Ω) := ∏ i ∈ A, spin (σ i)
def field (A : Finset V) (σ : Ω) := ∑ i ∈ A, spin (σ i)
def antisym (f : (Ω) → ℝ) := ∀ σ, f (reverseSpin σ) = -f σ

theorem spin_rise {σ τ : Ω} (h : below σ τ) (i : V) : spin (σ i)≤spin (τ i) := by
  have u := h i
  cases a : σ i <;> cases b : τ i <;> norm_num [spin]
  simp_all

theorem field_rise (A : Finset V) : rising (field A) := by
  intro σ τ h
  exact sum_le_sum fun i _ => spin_rise h i

theorem reverse_field (A : Finset V) : antisym (field A) := by
  intro σ
  unfold field
  rw [←sum_neg_distrib]
  refine sum_congr rfl ?_
  intro i _
  unfold reverseSpin
  cases σ i <;> norm_num [spin]

theorem signs (A : Finset V) (σ : Ω) : |parity A σ|=1 := by
  induction A using Finset.induction_on with
  | empty => simp [parity]
  | @insert a A h ih =>
    rw [parity,prod_insert h,abs_mul,←parity,ih]
    cases σ a <;> norm_num [spin]

theorem variation (A : Finset V) {σ τ : Ω} (h : below σ τ) :
    |parity A τ-parity A σ| ≤ field A τ-field A σ := by
  induction A using Finset.induction_on with
  | empty => simp [parity,field]
  | @insert a A ha ih =>
    have s := spin_rise h a
    have t : |spin (τ a)|=1 := by cases τ a <;> norm_num [spin]
    simp only [parity,prod_insert ha,field,sum_insert ha]
    change |spin (τ a)*parity A τ-spin (σ a)*parity A σ| ≤
      spin (τ a)+field A τ-(spin (σ a)+field A σ)
    calc
      _ = |spin (τ a)*(parity A τ-parity A σ)+(spin (τ a)-spin (σ a))*parity A σ| :=
        congrArg abs (by ring)
      _ ≤ _ := by
        apply le_trans (abs_add _ _)
        rw [abs_mul,abs_mul,t,signs,abs_of_nonneg (sub_nonneg.mpr s)]
        linarith

theorem rising_pair (A : Finset V) :
    rising (fun σ => field A σ + parity A σ) ∧
    rising (fun σ => field A σ - parity A σ) := by
  constructor
  · intro σ τ h
    have b := abs_le.mp (variation A h)
    dsimp only
    linarith [b.1]
  · intro σ τ h
    have b := abs_le.mp (variation A h)
    dsimp only
    linarith [b.2]

theorem reverse_jump (q : ℝ) (S : Finset V) (v : V) (σ : Ω) :
    jump q S v (reverseSpin σ)=jump q S v σ := by
  have h (a b : Bool) : ((!a) = (!b)) ↔ a=b := by cases a <;> cases b <;> decide
  simp only [jump,reverseSpin,h]

theorem reverse_toggle (σ : Ω) (v : V) :
    toggle v (reverseSpin σ)=reverseSpin (toggle v σ) := by
  funext i
  by_cases h : i=v
  · subst i; simp [toggle,reverseSpin]
  · simp [toggle,reverseSpin,h]

theorem reverse_act (q : ℝ) (S : Finset V) (v : V) {f : (Ω) → ℝ} (h : antisym f) :
    antisym (act q S v f) := by
  intro σ
  rw [act,act,reverse_jump,reverse_toggle,h,h]
  ring

def batch (q : ℝ) (N : V → Finset V) : List V → ((Ω) → ℝ) → (Ω) → ℝ
  | [],f => f
  | i::l,f => act q (N i) i (batch q N l f)

def grow (q : ℝ) (N : V → Finset V) (l : ℕ → List V) (f : (Ω) → ℝ) :
    ℕ → (Ω) → ℝ
  | 0 => f
  | k+1 => batch q N (l k) (grow q N l f k)

def read (q : ℝ) (N : V → Finset V) (l : ℕ → List V) (f : (Ω) → ℝ) (k : ℕ) :=
    grow q N l f k topSpin

variable {q : ℝ} (hq : 0≤q) (ht : q≤1)
variable (N : V → Finset V) (l : ℕ → List V)
theorem batch_rise (a : List V) {f : (Ω) → ℝ} (h : rising f) :
    rising (batch q N a f) := by
  induction a with
  | nil => exact h
  | cons i l ih => exact Fast190.preserves hq ht _ _ ih

theorem grows {f : (Ω) → ℝ} (h : rising f) (k : ℕ) : rising (grow q N l f k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact batch_rise hq ht N (l k) ih

theorem start (a : List V) {f : (Ω) → ℝ} (h : rising f) :
    batch q N a f topSpin ≤ f topSpin := by
  induction a with
  | nil => exact le_rfl
  | cons i a ih =>
    have d : batch q N a f (toggle i topSpin) ≤ batch q N a f topSpin :=
      batch_rise hq ht N a h (fun _ _ => rfl)
    have u : 0 ≤ jump q (N i) i topSpin :=
      le_trans (by positivity) (jump_bounds hq ht (N i) i topSpin).1
    rw [batch,act]
    nlinarith [mul_le_mul_of_nonneg_left d u]

theorem decreases {f : (Ω) → ℝ} (h : rising f) (k : ℕ) :
    read q N l f (k+1) ≤ read q N l f k :=
  start hq ht N (l k) (grows hq ht N l h k)

theorem batch_odd (a : List V) {f : (Ω) → ℝ} (h : antisym f) :
    antisym (batch q N a f) := by
  induction a with
  | nil => exact h
  | cons i a ih => exact reverse_act q _ _ ih

theorem nonnegative (A : Finset V) (k : ℕ) :
    0 ≤ read q N l (field A) k := by
  have odd : antisym (grow q N l (field A) k) := by
    induction k with
    | zero => exact reverse_field A
    | succ k ih => exact batch_odd N _ ih
  have x : grow q N l (field A) k (reverseSpin topSpin) ≤ grow q N l (field A) k topSpin :=
    grows hq ht N l (field_rise A) k (fun _ _ => rfl)
  rw [odd] at x
  unfold read
  linarith


theorem linear_batch (a : List V) (f g : (Ω) → ℝ) (r : ℝ) :
    batch q N a (fun σ => f σ+r*g σ) = fun σ => batch q N a f σ+r*batch q N a g σ := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    funext σ
    simp only [batch,ih,act]
    ring

theorem linear (k : ℕ) (f g : (Ω) → ℝ) (r : ℝ) :
    read q N l (fun σ => f σ+r*g σ) k = read q N l f k+r*read q N l g k := by
  have e : grow q N l (fun σ => f σ+r*g σ) k =
      fun σ => grow q N l f k σ+r*grow q N l g k σ := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [grow,ih,linear_batch]
  exact congrFun e topSpin

def changeAt (q : ℝ) (N : V → Finset V) (l : ℕ → List V) (A : Finset V) (k : ℕ) :=
    read q N l (parity A) (k+1) - read q N l (parity A) k

theorem one_step (A : Finset V) (k : ℕ) :
    |changeAt q N l A k| ≤ read q N l (field A) k-read q N l (field A) (k+1) := by
  have a := decreases hq ht N l (rising_pair A).1 k
  have b := decreases hq ht N l (rising_pair A).2 k
  have e (m : ℕ) := linear (q:=q) N l m (field A) (parity A) 1
  have d (m : ℕ) := linear (q:=q) N l m (field A) (parity A) (-1)
  simp only [one_mul] at e
  simp only [neg_mul,one_mul,← sub_eq_add_neg] at d
  rw [e,e] at a
  rw [d,d] at b
  rw [changeAt,abs_le]
  constructor <;> linarith

theorem total (A : Finset V) (m : ℕ) :
    ∑ k ∈ range m, |changeAt q N l A k| ≤ (A.card : ℝ) := by
  have e : (∑ k ∈ range m, |changeAt q N l A k|)+read q N l (field A) m ≤ A.card := by
    induction m with
    | zero => simp [read,grow,field,topSpin,spin]
    | succ m ih => rw [sum_range_succ]; linarith [one_step hq ht N l A m]
  linarith [nonnegative hq ht N l A m]

theorem absolute (A : Finset V) : Summable (fun k => |changeAt q N l A k|) :=
  summable_of_sum_range_le (fun _ => abs_nonneg _) (total hq ht N l A)

#print axioms variation
#print axioms rising_pair
#print axioms reverse_act
#print axioms grows
#print axioms decreases
#print axioms nonnegative
#print axioms linear
#print axioms one_step
#print axioms total
#print axioms absolute
end
end Dynamics190
