import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace RibbonRecursion
open scoped BigOperators
abbrev Mask := ℕ × ℕ
def toggle (x e : Mask) : Mask := (x.1 ^^^ e.1,x.2 ^^^ e.2)
noncomputable def edgeSum (t : ℝ) : List Mask → Mask → (Mask → ℝ) → ℝ
  | [],x,f => f x
  | e::es,x,f => edgeSum t es x f + t*edgeSum t es (toggle x e) f

-- An arbitrary exterior payoff can be attached after any number of layers.
theorem accumulate {ι : Type*} [Fintype ι] (t : ℝ) (es : List Mask)
    (x : Mask) (f : ι → Mask → ℝ) (w : ι → ℝ) :
    edgeSum t es x (fun m => ∑ i, f i m*w i) =
    ∑ i, edgeSum t es x (f i)*w i := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    simp only [edgeSum,ih,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

open Classical in
theorem local_transfer (t : ℝ) (es : List Mask) {ι : Type*} [Fintype ι]
    (inMask : ℕ) (mask : ι → ℕ) (w : ι → ℝ) :
    edgeSum t es (0,0) (fun m => ∑ i,
      (if m=(inMask,mask i) then (1:ℝ) else 0)*w i) =
    ∑ i, edgeSum t es (0,0) (fun m => if m=(inMask,mask i) then 1 else 0)*w i :=
  accumulate t es _ _ w

noncomputable def action {ι : Type*} [Fintype ι]
    (M : ι → ι → ℝ) (v : ι → ℝ) (i : ι) := ∑ j,M i j*v j
theorem positive_powers {ι : Type*} [Fintype ι] (M : ι → ι → ℝ)
    (hM : ∀ i j, 0≤M i j) (v : ι → ℝ) (c : ℝ) (hc : 0≤c)
    (upper : ∀ i, action M v i ≤ c*v i) (n : ℕ) :
    ∀ i, ((action M)^[n]) v i ≤ c^n*v i := by
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply',action]
    calc
      _ ≤ ∑ j, M i j*(c^n*v j) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (hM i j)
      _ = c^n*action M v i := by
        simp only [action,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ c^n*(c*v i) := mul_le_mul_of_nonneg_left (upper i) (pow_nonneg hc _)
      _ = _ := by rw [pow_succ]; ring
-- One skew step crosses a boundary in 2w-1 transverse positions,
-- whereas an axial step does so in w positions.
theorem three_layer_cut (w : ℕ) (hw : 1≤w) :
    2*((w^2-(w-1)^2)+w)+2*w = 8*w-2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  have H : (1+k)^2=k^2+(2*k+1) := by ring
  simp [Nat.add_sub_cancel_left]
  omega

theorem cuts_pressure (t : ℝ) (ht : 0≤t) (correlations : List ℝ)
    (hp : ∀ x ∈ correlations, 0≤x ∧ x≤1) :
    0 ≤ (correlations.map (fun x => Real.log (1+t*x))).sum ∧
    (correlations.map (fun x => Real.log (1+t*x))).sum ≤
       correlations.length * Real.log (1+t) := by
  induction correlations with
  | nil => simp
  | cons y ys ih =>
    have hy := hp y (by simp)
    obtain ⟨h₁,h₂⟩ := ih (fun x hx => hp x (by simp [hx]))
    have h₃ := Real.log_nonneg (show 1≤1+t*y by nlinarith [mul_nonneg ht hy.1])
    have h₄ := Real.log_le_log (show 0<1+t*y by nlinarith [mul_nonneg ht hy.1])
        (show 1+t*y≤1+t by nlinarith [mul_nonneg ht (sub_nonneg.mpr hy.2)])
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    constructor <;> linarith
end RibbonRecursion

namespace TetraTrial
-- Six high-temperature legs. An occupied leg carries sqrt(t) at each end.
def bits (s : Nat) := ((List.range 6).filter s.testBit).length
def choices (m : Nat) := (List.range 64).filter (fun u => u &&& m == u)
def advance (m : Nat) (st : Nat × Nat) := (choices m).filterMap fun u =>
  let old := st.1 &&& m
  if bits old % 2 = bits u % 2 then
    some (st.1 ^^^ old ^^^ u,st.2+bits old+bits u)
  else none
def orders := [7,25,42,52]
def counts (order : List Nat) :=
  let states := order.foldl (fun l m => l.bind (advance m)) [(0,0)]
  (List.range 13).map fun i => states.count (3,2*i)
theorem two_orders :
    counts orders = [0,0,1,2,2,2,1,0,0,0,0,0,0] ∧
    counts orders.reverse = [0,1,0,0,4,3,0,0,0,0,0,0,0] := by native_decide
theorem residual (t : ℝ) :
    (t^2+2*t^3+2*t^4+2*t^5+t^6)-(t+4*t^4+3*t^5)=t*(t-1)^3*(t+1)^2 := by ring
end TetraTrial
