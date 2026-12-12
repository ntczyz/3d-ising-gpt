import Corner160Box
open Tile148 Finset Real
open scoped BigOperators
noncomputable section
namespace Contrast164

abbrev Col := Bool × Bool × Bool

def link (r : ℝ) (x y : Bool) := 1+r*spin x*spin y

def same (r : ℝ) (a b : Bool) := if a=b then r else 0

theorem doubled (K : ℝ) (a b x y : Bool) :
    exp (K*(spin x*spin y)) * exp (K*((spin x*spin a)*(spin y*spin b))) =
    (if a=b then cosh (2*K) else 1) * link (same (tanh (2*K)) a b) x y := by
  rw [←exp_add]
  by_cases h : a=b
  · subst b
    have e : K*(spin x*spin y)+K*((spin x*spin a)*(spin y*spin a)) =
        2*K*(spin x*spin y) := by
      linear_combination K*spin x*spin y*Pauli149.spin_sq a
    rw [e,←Fold160.IsingWeight,Fold160.val,link,same,if_pos rfl,if_pos rfl,
      Real.tanh_eq_sinh_div_cosh]
    dsimp
    field_simp [(cosh_pos (2*K)).ne']
    ring
  · have e : K*(spin x*spin y)+K*((spin x*spin a)*(spin y*spin b)) = 0 := by
      cases a <;> cases b <;> cases x <;> cases y <;> simp [spin] at h ⊢
    simp [e,link,same,h]

def horiz (p q r : ℝ) (F : Col → ℝ) (y : Col) :=
  (∑ x : Col, F x * link p x.1 y.1 * link q x.2.1 y.2.1 * link r x.2.2 y.2.2) / 8

def mode (a b c : ℝ) (x : Col) :=
  1 + a*spin x.1*spin x.2.1 + b*spin x.2.1*spin x.2.2 + c*spin x.1*spin x.2.2

set_option maxHeartbeats 1000000 in
theorem diagonal (p q r a b c : ℝ) :
    horiz p q r (mode a b c) = mode (p*q*a) (q*r*b) (p*r*c) := by
  funext y
  have hf : spin false = 1 := rfl
  have ht : spin true = -1 := rfl
  simp only [horiz,Col,Fintype.sum_prod_type,Fintype.sum_bool,mode,link,hf,ht,
    mul_one,mul_neg,neg_mul]
  ring

def vert (u : ℝ) (a x : Col) :=
  link (same u a.1 a.2.1) x.1 x.2.1 * link (same u a.2.1 a.2.2) x.2.1 x.2.2

def advance (u : ℝ) (a b : Col) (F : Col → ℝ) (y : Col) :=
  vert u b y * horiz (same u a.1 b.1) (same u a.2.1 b.2.1) (same u a.2.2 b.2.2) F y

def cap : Col := (false,false,false)
def inside (b : Bool) : Col := (b,true,false)
def guardCol := inside false
def start (u : ℝ) := advance u cap guardCol (vert u cap)
def step (u : ℝ) (b : Bool) (F : Col → ℝ) :=
  advance u (inside b) guardCol (advance u guardCol (inside b) F)
def finish (u : ℝ) (F : Col → ℝ) := (∑ x : Col, advance u guardCol cap F x) / 8

theorem cap_mode (u : ℝ) : vert u cap = mode u u (u^2) := by
  funext x
  simp [vert,cap,same,link,mode]
  linear_combination u^2*spin x.1*spin x.2.2*Pauli149.spin_sq x.2.1

theorem start_mode (u : ℝ) : start u = mode 0 0 (u^4) := by
  funext x
  rw [start,cap_mode,advance,diagonal]
  dsimp [mode,vert,guardCol,inside,cap,same,link]
  ring

theorem step_mode (u c : ℝ) (b : Bool) :
    step u b (mode 0 0 c) = mode 0 0 (if b then 0 else u^4*c) := by
  have move : advance u guardCol (inside b) (mode 0 0 c) =
      if b then mode u 0 0 else mode 0 0 (u^2*c) := by
    funext x
    rw [advance,diagonal]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      dsimp [mode,vert,guardCol,inside,same,link] <;> ring
  funext x
  rw [step,move,advance]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,diagonal] <;>
    dsimp [mode,vert,guardCol,inside,same,link] <;> ring

theorem finish_mode (u c : ℝ) : finish u (mode 0 0 c) = 1+u^4*c := by
  simp only [finish,advance,diagonal,cap_mode]
  simp [Col,Fintype.sum_prod_type,Fintype.sum_bool,mode,spin,same,guardCol,cap,inside]
  ring

def run (u : ℝ) : (k : ℕ) → Config (Fin k) → (Col → ℝ)
  | 0, _ => start u
  | k+1, a => step u (a 0) (run u k (Fin.tail a))

theorem run_mode (u : ℝ) (k : ℕ) (a : Config (Fin k)) :
    run u k a = mode 0 0 (if ∀ i, a i=false then u^(4*k+4) else 0) := by
  induction k with
  | zero => simp [run,start_mode]
  | succ k ih =>
    rw [run,ih,step_mode]
    have e : 4*(k+1)+4=4+(4*k+4) := by omega
    rw [e,pow_add u 4 (4*k+4)]
    cases h : a 0 <;> simp [Fin.tail,Fin.forall_fin_succ,h]

def strip (K : ℝ) (k : ℕ) (a : Config (Fin k)) := finish (tanh (2*K)) (run (tanh (2*K)) k a)

theorem strip_exact (K : ℝ) (k : ℕ) (a : Config (Fin k)) :
    strip K k a = if ∀ i, a i=false then 1+tanh (2*K)^(4*k+8) else 1 := by
  rw [strip,run_mode,finish_mode,show 4*k+8=4+(4*k+4) by omega,pow_add _ 4 (4*k+4)]
  split <;> simp

#print axioms doubled
#print axioms diagonal
#print axioms step_mode
#print axioms strip_exact
end Contrast164
