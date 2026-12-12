import Corner159Cancel
import Flip159Positive
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner155 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Corner159
variable {n : ℕ} {t : ℝ}

def NN {X : Type*} (C : Sq X) := ∀ i j,0≤C i j
theorem NN.mul {X : Type*} [Fintype X] {M N : Sq X} (a : NN M) (b : NN N) :
    NN (M*N) := fun i j => sum_nonneg (fun k _ => mul_nonneg (a i k) (b k j))

theorem gate_nn (ht : 0<t) (lt : t<1) (n : ℕ) : NN (kernel (gate t) n) := by
  intro u v
  unfold kernel
  apply prod_nonneg
  intro i _
  unfold gate waitV swapV
  split_ifs <;> nlinarith

theorem strings_pos (ht : 0<t) (lt : t<1) (w : L n) : 0<strings t n w := by
  apply prod_pos
  intro i _
  have a := Flip159.charges_sq w i
  have p : -1≤charges n w i := by nlinarith
  nlinarith

theorem diagonal_nn (ht : 0<t) (lt : t<1) (c : U) (hc : c false=false) (n : ℕ) :
    NN (diagonal t c n) := by
  intro x y
  rw [diagonal,Matrix.diagonal_mul]
  exact mul_nonneg (strings_pos ht lt _).le (Flip159.links_nonneg ht lt c hc n x y)

theorem filling_nn (ht : 0<t) (lt : t<1) (c : U) (hc : c false=false)
    {C : Sq (L n)} (h : NN C) : NN (filling t c C) := by
  have d := diagonal_nn ht lt c hc n
  intro x y
  rw [filling,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg ((Words155.physical ht lt F).d c).le (((d.mul h).mul d) x y)

theorem reduced_nn (ht : 0<t) (lt : t<1) {C : Sq (L n)} (h : NN C) :
    NN (reduced t C) := by
  intro x y
  rw [reduced]
  split
  · apply sum_nonneg
    intro a ha
    have m := (mem_filter.mp ha).2
    unfold selected
    apply mul_nonneg _ (filling_nn ht lt a m h _ _)
    simp only [atom,m,Bool.false_eq_true,if_false]
    split_ifs <;> norm_num
  · exact le_rfl

def positivePath (t : ℝ) : (n : ℕ) → Sq (L n)
  | 0 => fun _ _ => 1
  | n+1 => kernel (gate t) (n+1) * reduced t (positivePath t n) * kernel (gate t) (n+1)

theorem path_eq (t : ℝ) (n : ℕ) : positivePath t n=path t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [positivePath,ih,←reduce,path,grow]

theorem path_nn (ht : 0<t) (lt : t<1) (n : ℕ) : NN (positivePath t n) := by
  induction n with
  | zero => exact fun _ _ => zero_le_one
  | succ n ih =>
    rw [positivePath]
    exact ((gate_nn ht lt _).mul (reduced_nn ht lt ih)).mul (gate_nn ht lt _)

theorem positive_model (ht : 0<t) (lt : t<1) (c : U) (hc : c false=false) (n : ℕ) :
    let M := diagonal t c n * positivePath t n
    M=rep (Corner156.dressed t F c n) ∧ NN M := by
  refine ⟨?_,(diagonal_nn ht lt c hc n).mul (path_nn ht lt n)⟩
  rw [path_eq,model]

#print axioms gate_nn
#print axioms strings_pos
#print axioms reduced_nn
#print axioms path_eq
#print axioms path_nn
#print axioms positive_model
end Corner159
