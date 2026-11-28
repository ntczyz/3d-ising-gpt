import BranchWeight132

namespace BranchSum132
open TripodFamily131 BranchWeight132 RodBranch131 PowerSeries
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

def corners {R : Type*} [Sub R] (f : ℕ → ℕ → ℕ → R) (x a y b z c : ℕ) :=
  ((f a b c-f x b c)-(f a y c-f x y c))-((f a b z-f x b z)-(f a y z-f x y z))

theorem telescope {R : Type*} [AddCommGroup R] (f : ℕ → R) (n : ℕ) :
    (∑ i∈Finset.range n,(f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; abel

theorem sum_box {R : Type*} [AddCommGroup R] (f : ℕ → ℕ → ℕ → R) (A B C : ℕ) :
    (∑ a∈Finset.range A, ∑ b∈Finset.range B, ∑ c∈Finset.range C,difference f a b c)=
      corners f 0 A 0 B 0 C := by
  let dx := fun a b c => f (a+1) b c-f a b c
  have x (b c : ℕ) : (∑ a∈Finset.range A,dx a b c)=f A b c-f 0 b c := telescope (fun a => f a b c) A
  have y (a c : ℕ) : (∑ b∈Finset.range B,(dx a (b+1) c-dx a b c))=dx a B c-dx a 0 c :=
    telescope (fun b => dx a b c) B
  have z (a b : ℕ) : (∑ c∈Finset.range C,difference f a b c)=
      (dx a (b+1) C-dx a b C)-(dx a (b+1) 0-dx a b 0) :=
    telescope (fun c => dx a (b+1) c-dx a b c) C
  simp_rw [z]
  have middle (a : ℕ) :
      (∑ b∈Finset.range B,((dx a (b+1) C-dx a b C)-(dx a (b+1) 0-dx a b 0)))=
      (dx a B C-dx a 0 C)-(dx a B 0-dx a 0 0) := by
    rw [Finset.sum_sub_distrib,y,y]
  simp_rw [middle]
  simp only [Finset.sum_sub_distrib,x,corners]

def plus (f : ℕ → ℕ → ℕ → S) (x a y b z c : ℕ) :=
  f a b c*f x y c*f x b z*f a y z
def minus (f : ℕ → ℕ → ℕ → S) (x a y b z c : ℕ) :=
  f x b c*f a y c*f a b z*f x y z
def cross (f : ℕ → ℕ → ℕ → S) (x a y b z c : ℕ) :=
  plus f x a y b z c*(minus f x a y b z c)⁻¹

theorem inverse_gain {v : S} (hv : constantCoeff ℝ v=1) : gain v⁻¹= -gain v := by
  have u : constantCoeff ℝ v⁻¹=1 := by simp [constantCoeff_inv,hv]
  have h := gain_mul u hv
  rw [inv_unit hv,gain,Pressure131.E_one,mul_zero,zero_mul] at h
  linear_combination -h

theorem cross_gain (f : ℕ → ℕ → ℕ → S) (unit : ∀ a b c,constantCoeff ℝ (f a b c)=1)
    (x a y b z c : ℕ) : gain (cross f x a y b z c)=corners (fun i j k => gain (f i j k)) x a y b z c := by
  unfold cross plus minus corners
  simp [gain_mul,inverse_gain,constantCoeff_inv,unit]
  abel

theorem Qunit (i j k : ℕ) : constantCoeff ℝ (Qarm i j k)=1 :=
  Linked131.Qunit _ _ (fun t _ => CubicSupport131.ground t)

theorem single (a b c k : ℕ) :
    coeff ℝ k (gain (cross Qarm a (a+1) b (b+1) c (c+1)))=
      weight k (arms (a+1) (b+1) (c+1)) := by
  simp only [cross_gain _ Qunit,←E_log]
  exact BranchWeight132.physical a b c k

theorem sum_physical (A B C k : ℕ) :
    (∑ a∈Finset.range A, ∑ b∈Finset.range B, ∑ c∈Finset.range C,
       weight k (arms (a+1) (b+1) (c+1)))=coeff ℝ k (gain (cross Qarm 0 A 0 B 0 C)) := by
  simp_rw [←BranchWeight132.physical]
  simp only [←map_sum,sum_box,cross_gain _ Qunit,←E_log]

end
end BranchSum132
