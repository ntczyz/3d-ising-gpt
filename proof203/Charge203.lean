import Along203
namespace Average203
open Finset Real
noncomputable section
variable {I : Type*} [DecidableEq I]

theorem charge (L : List I) (u : ℝ) (hu : 0≤u) (hu' : u≤1)
    (f : F I) (p : I → F I) (lo hi : ℝ) (hp : 0<lo) (hq : 0<hi)
    (ins : ∀ i ∈ L,∀ b,f (insert i b)-f b=log (p i b))
    (low : ∀ i ∈ L,∀ b,lo≤p i b)
    (high : ∀ i ∈ L,∀ M : List I,M.Sublist L → avg M u (p i) ∅ ≤ hi) :
    u*L.length*log lo ≤ avg L u f ∅-f ∅ ∧
    avg L u f ∅-f ∅ ≤ u*L.length*log hi := by
  induction L with
  | nil => simp [avg]
  | cons i L ih =>
    have lims := ih (fun j hj => ins j (by simp [hj])) (fun j hj => low j (by simp [hj]))
      (fun j hj M sub => high j (by simp [hj]) M (sub.cons i))
    have pl := low i (by simp)
    have al := avg_mono L u ∅ (fun _ => log lo) (fun b => log (p i b)) hu hu'
      (fun b => log_le_log hp (pl b))
    rw [avg_const] at al
    have au := avg_log L u ∅ (p i) hu hu' (fun b => lt_of_lt_of_le hp (pl b)) hi hq
      (high i (by simp) L ((List.Sublist.refl L).cons i))
    have inc : avg L u f (insert i ∅) - avg L u f ∅ =
        avg L u (fun b => log (p i b)) ∅ := by
      rw [insert_avg,←avg_sub]
      exact congrArg (fun g => avg L u g ∅) (funext (ins i (by simp)))
    rw [avg,List.length_cons,Nat.cast_succ]
    constructor <;> linarith only [lims,mul_le_mul_of_nonneg_left al hu,
      mul_le_mul_of_nonneg_left au hu,congrArg (fun a => u*a) inc]

theorem pay {u D C g r : ℝ} (hu : u≤1/2) (h : 0≤C) (hg : 0≤g)
    (hd : 2*C≤D) (bill : r≤C*g) : (1-u)*(-D*g)+r≤0 := by
  have hz : 0≤D := by linarith
  have v : C≤(1-u)*D := by nlinarith [mul_le_mul_of_nonneg_right hu hz]
  linarith only [bill,mul_le_mul_of_nonneg_right v hg]

theorem comparison (L : List I) (u D C : ℝ) (hu : 0<u) (hu' : u≤1/2)
    (hc : 0≤C) (hd : 2*C≤D) (f g : ℝ → F I) (r : ℝ → I → F I)
    (der : ∀ v ∈ Set.Icc 0 u,∀ b,HasDerivAt (fun x => f x b) (-D*g v b) v)
    (gp : ∀ v ∈ Set.Icc 0 u,∀ b,0≤g v b)
    (rp : ∀ v ∈ Set.Icc 0 u,∀ i ∈ L,∀ b,0≤r v i b)
    (step : ∀ v ∈ Set.Icc 0 u,∀ i ∈ L,∀ b,f v (insert i b)-f v b≤r v i b)
    (bill : ∀ v ∈ Set.Icc 0 u,∀ b,total L (r v) b≤C*g v b) :
    avg L u (f u) ∅ ≤ f 0 ∅ := by
  refine dominate L ∅ u hu (by linarith) f (fun v b => -D*g v b) r der rp step ?_
  exact fun v hv b => pay (le_trans hv.2 hu') hc (gp v hv b) hd (bill v hv b)

#print axioms charge
#print axioms pay
#print axioms comparison
end
end Average203
