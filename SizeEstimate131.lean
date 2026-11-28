import CubeEstimate131

namespace SizeEstimate131
open CubeEstimate131 RectGas130 JetDisk130
open scoped BigOperators
noncomputable section

def major (d : D) : ℝ := (2/25)*3*((d.1:ℝ)+2)*((d.2.1:ℝ)+2)*((d.2.2:ℝ)+2)
theorem majorizes (d : D) : size d≤major d := by
  classical
  obtain ⟨a,b,c⟩ := d
  let x:=a+1
  let y:=b+1
  let z:=c+1
  have smaller : (inside x y z).card≤(sites x y z).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have edges := EvenWall130.sum_sites x y z (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,mul_one] at edges
  rw [edges] at smaller
  change ((inside x y z).card:ℝ)*(2/25)≤(2/25)*3*((a:ℝ)+2)*((b:ℝ)+2)*((c:ℝ)+2)
  have h := (Nat.cast_le (α:=ℝ)).mpr smaller
  simp only [x,y,z,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at h
  dsimp only [x,y,z]
  nlinarith only [h,show 0≤(a:ℝ)*b by positivity,show 0≤(a:ℝ)*c by positivity,
    show 0≤(b:ℝ)*c by positivity,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) c]

def bound : List (ℝ × D) → ℝ
  | [] => 0
  | (u,d)::l => |u| *major d +bound l
theorem major_sum (l : List (ℝ × D)) : allowance l≤bound l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    obtain ⟨u,d⟩ := x
    exact add_le_add (mul_le_mul_of_nonneg_left (majorizes d) (abs_nonneg _)) ih

theorem mass_bound (m : ℕ) :
    (2/25:ℝ)+allowance (stencil m)/18 ≤ (2/25)*(1+20*((m:ℝ)+5)^3) := by
  apply (add_le_add_left (div_le_div_of_nonneg_right (major_sum (stencil m)) (by norm_num : (0:ℝ)≤18)) _).trans
  simp only [stencil,bound,major,abs_mul,abs_pow,Nat.abs_cast,abs_neg,abs_one,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]
  norm_num
  nlinarith only [Nat.cast_nonneg (α:=ℝ) m,sq_nonneg (m:ℝ),show (0:ℝ)≤(m:ℝ)^3 by positivity]

theorem correlation_error (m : ℕ) (K : ℝ) (low : Real.exp (-2*K)<radius) :
    let w := Real.exp (-2*K)
    |approximation m w-FreeState105.correlation K 1| ≤
      (2/25)*(1+20*((m:ℝ)+5)^3)*(70*w)^(4*m+14) :=
  (physical_error m K low).trans
    (mul_le_mul_of_nonneg_right (mass_bound m) (by positivity))
end
end SizeEstimate131
