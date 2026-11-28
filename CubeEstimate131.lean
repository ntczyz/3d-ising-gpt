import RodCorrection131

namespace CubeEstimate131
open scoped BigOperators
open LimitWall130 JetDisk130 RectGas130 RealJetValue130 RodCorrection131
noncomputable section
abbrev D := ℕ × ℕ × ℕ

def bonds (d : D) := inside (d.1+1) (d.2.1+1) (d.2.2+1)
def layer (d : D) (k : ℕ) := energy k d.1 d.2.1 d.2.2
def value (d : D) (w : ℝ) :=
  let G := grid (d.1+1) (d.2.1+1) (d.2.2+1)
  ∑ e∈bonds d, 2*(1-G.Z (fun _ => w) ((bonds d).erase e)/G.Z (fun _ => w) (bonds d))

theorem local_sum (d : D) (k : ℕ) : layer d k =
    ∑ e∈bonds d,c (defectSeries (grid (d.1+1) (d.2.1+1) (d.2.2+1)) (bonds d) e) k := by
  unfold layer energy Place131.brick
  rw [PhysicalSupport131.physical_F,←Pressure131.total,map_sum]
  rfl

theorem sum_budget {I : Type*} (S : Finset I) (f : I → ℕ → ℝ) (b : I → ℝ)
    (h : ∀ i∈S,Budget (f i) radius (b i)) :
    Budget (fun k => ∑ i∈S,f i k) radius (∑ i∈S,b i) := by
  intro n
  calc
    _ ≤ ∑ k∈Finset.range n,(∑ i∈S,|f i k|)*radius^k :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
        (Finset.abs_sum_le_sum_abs _ _) (by positivity))
    _ = ∑ i∈S,∑ k∈Finset.range n,|f i k| *radius^k := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => h i hi n)

def size (d : D) : ℝ := (bonds d).card*(2/25)
theorem layer_budget (d : D) : Budget (layer d) radius (size d) := by
  simp only [Budget,local_sum]
  have h := sum_budget (bonds d)
    (fun i => c (defectSeries (grid (d.1+1) (d.2.1+1) (d.2.2+1)) (bonds d) i))
    (fun _ => 2/25) (fun i _ => defect_budget (RingHom.id ℝ) (fun _ => rfl) _ _ _ _ i)
  simpa only [Finset.sum_const,nsmul_eq_mul,size] using h

theorem physical_value (d : D) (w : ℝ) (hw : |w|≤radius) :
    (∑' k : ℕ, layer d k*w^k)=value d w := by
  let loc := fun e => c (defectSeries (grid (d.1+1) (d.2.1+1) (d.2.2+1)) (bonds d) e)
  have h (e : Bond) : HasSum (fun k : ℕ => loc e k*w^k)
      (2*(1-(grid (d.1+1) (d.2.1+1) (d.2.2+1)).Z (fun _ => w) ((bonds d).erase e)/
        (grid (d.1+1) (d.2.1+1) (d.2.2+1)).Z (fun _ => w) (bonds d))) := by
    have sm := absolute (by norm_num : 0<radius)
      (defect_budget (RingHom.id ℝ) (fun _ => rfl) (d.1+1) (d.2.1+1) (d.2.2+1) (bonds d) e) w hw
    exact (real_value _ _ _ _ _ _ hw ▸ sm.of_norm.hasSum)
  have eqn := (hasSum_sum (s:=bonds d) (fun e _ => h e)).tsum_eq
  simpa only [value,local_sum,Finset.sum_mul,loc] using eqn

def stencil (m : ℕ) : List (ℝ × D) :=
  let v := (m:ℝ)^2
  [(1,m+3,m+3,m+3),(-3,m+2,m+2,m+2),(3,m+1,m+1,m+1),(-1,m,m,m),
   (v,m+2,1,1),(-2*v,m+1,1,1),(v,m,1,1),
   (v,1,m+2,1),(-2*v,1,m+1,1),(v,1,m,1),
   (v,1,1,m+2),(-2*v,1,1,m+1),(v,1,1,m)]

def linear (f : D → ℝ) : List (ℝ × D) → ℝ
  | [] => 0
  | (u,d)::tail => u*f d+linear f tail
def allowance : List (ℝ × D) → ℝ
  | [] => 0
  | (u,d)::tail => |u| *size d+allowance tail

theorem stencil_exact (m k : ℕ) (hk : k<4*m+14) :
    linear (fun d => layer d k) (stencil m)=18*(CubicBranch130.coeff k:ℝ) := by
  rw [←corrected_exact m k hk]
  simp only [linear,stencil,layer,corrected,FourCubes131.delta,rods,second]
  ring

theorem linear_budget (l : List (ℝ × D)) :
    Budget (fun k => linear (fun d => layer d k) l) radius (allowance l) := by
  induction l with
  | nil => intro N; simp [linear,allowance]
  | cons p tail ih =>
    obtain ⟨u,d⟩ := p
    intro n
    let rest := fun k => linear (fun d => layer d k) tail
    calc
      _ ≤ ∑ k∈Finset.range n,(|u| *|layer d k|+|rest k|)*radius^k := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right ((abs_add _ _).trans_eq (by rw [abs_mul])) (by positivity)
      _ = |u| *(∑ k∈Finset.range n,|layer d k| *radius^k)+∑ k∈Finset.range n,|rest k| *radius^k := by
        simp only [add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (layer_budget d n) (abs_nonneg _)) (ih n)

theorem scalar_value (l : List (ℝ × D)) (w : ℝ) (hw : |w|≤radius) :
    HasSum (fun k : ℕ => linear (fun d => layer d k) l*w^k) (linear (fun d => value d w) l) := by
  induction l with
  | nil => simp [linear,hasSum_zero]
  | cons p tail ih =>
    obtain ⟨u,d⟩ := p
    have s := (absolute (by norm_num : 0<radius) (layer_budget d) w hw).of_norm.hasSum
    rw [physical_value _ _ hw] at s
    simpa only [linear,add_mul,mul_assoc] using (s.mul_left u).add ih

def approximation (m : ℕ) (w : ℝ) := 1-linear (fun d => value d w) (stencil m)/18

theorem physical_error (m : ℕ) (K : ℝ) (low : Real.exp (-2*K)<radius) :
    let w := Real.exp (-2*K)
    |approximation m w-FreeState105.correlation K 1| ≤
      ((2/25)+allowance (stencil m)/18)*(70*w)^(4*m+14) := by
  let w:=Real.exp (-2*K)
  let l:=stencil m
  let N:=4*m+14
  let a := fun k => (CubicBranch130.coeff k:ℝ)
  let b := fun k => linear (fun d => layer d k) l
  have pos : 0<w := Real.exp_pos _
  have small : |w|≤radius := (abs_of_pos pos).trans_le low.le
  have ab := budget_limit (LexStable130.stable_map CubicBranch130.stable (Int.cast (R:=ℝ)))
    (fun n => LexThermo130.budget (CubicBranch130.boxes n))
  have A := remainder (by norm_num : 0<radius) ab w small N
  have B := remainder (by norm_num : 0<radius) (linear_budget l) w small N
  rw [(scalar_value l w small).tsum_eq] at B
  change |(∑' k : ℕ,a k*w^k)-∑ k∈Finset.range N,a k*w^k|≤_ at A
  change |linear (fun d => value d w) l-∑ k∈Finset.range N,b k*w^k|≤_ at B
  rw [Real.norm_eq_abs,abs_of_pos pos,show w/radius=70*w by unfold radius; ring] at A B
  have same : (∑ k∈Finset.range N,b k*w^k)=18*(∑ k∈Finset.range N,a k*w^k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show b k=18*a k from stencil_exact m k (Finset.mem_range.mp hk),mul_assoc]
  rw [same] at B
  dsimp only
  rw [CubicBranch130.cubic_ising K low]
  change |(1-linear (fun d => value d w) l/18)-(1-∑' k : ℕ,a k*w^k)|≤_
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp A).1,(abs_le.mp B).2],
    by linarith only [(abs_le.mp A).2,(abs_le.mp B).1]⟩
end
end CubeEstimate131
