import Dynamics190
import Mathlib.Topology.Order.Basic

/-! Comparing finite and infinite histories without a mixing rate
uniform in volume. The two-index hypotheses specify the exact paper
interfaces of the limit argument. -/
namespace Limit190
open Filter Finset
open scoped Topology BigOperators
noncomputable section

theorem swap (H : ℕ → ℕ → ℝ) (p g : ℕ → ℝ) (u : ℝ)
    (mono : ∀ n, Antitone (H n))
    (box : ∀ n, Tendsto (H n) atTop (𝓝 (g n)))
    (large : ∀ m, ∀ᶠ n in atTop, H n m = p m)
    (compare : ∀ n m, p m ≤ H n m)
    (limit : Tendsto g atTop (𝓝 u)) :
    Tendsto p atTop (𝓝 u) := by
  have low (m : ℕ) : u ≤ p m := by
    apply le_of_tendsto limit
    filter_upwards [large m] with n hn
    rw [←hn]
    apply le_of_tendsto (box n)
    filter_upwards [eventually_ge_atTop m] with k hk
    exact mono n hk
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨n,hn⟩ := (Metric.tendsto_atTop.mp limit) (ε/2) (by linarith)
  obtain ⟨m,hm⟩ := (Metric.tendsto_atTop.mp (box n)) (ε/2) (by linarith)
  refine ⟨m,fun j hj => ?_⟩
  have t := hn n le_rfl
  have s := hm j hj
  rw [Real.dist_eq,abs_lt] at t s ⊢
  constructor <;> linarith [compare n j,low j,t.2,s.2]

theorem signed (P Q f : ℕ → ℝ) {x y : ℝ}
    (a : Tendsto P atTop (𝓝 x)) (b : Tendsto Q atTop (𝓝 y))
    (eq : ∀ n, f n=P n-Q n) : Tendsto f atTop (𝓝 (x-y)) := by
  rw [show f=P-Q from funext eq]
  exact a.sub b

section
open Dynamics190
variable {V : Type*} [DecidableEq V]
theorem identity {q : ℝ} (hq : 0 ≤ q) (ht : q ≤ 1)
    (N : V → Finset V) (l : ℕ → List V) (A : Finset V)
    (u : ℝ) (limit : Tendsto (Dynamics190.read q N l (parity A)) atTop (𝓝 u)) :
    u = 1 + ∑' k, changeAt q N l A k := by
  have s : Summable (changeAt q N l A) :=
    (summable_abs_iff.mp (absolute hq ht N l A))
  have eq (m : ℕ) : 1+(∑ k ∈ range m, changeAt q N l A k) = Dynamics190.read q N l (parity A) m := by
    induction m with
    | zero => simp [Dynamics190.read,grow,topSpin,parity,Flip190.spin]
    | succ m ih =>
      rw [sum_range_succ,←add_assoc,ih,changeAt]
      ring
  have t := (tendsto_const_nhds (x:=(1:ℝ))).add s.hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique limit
  simpa only [eq] using t
end

section
variable {I : Type*} [Fintype I] [DecidableEq I]
def avg (p : I → ℝ) (g : I → ℝ) := ∑ i, p i*g i
def valid (p : I → ℝ) := (∀ i, 0 ≤ p i) ∧ (∑ i, p i)=1
theorem contraction (P : I → I → ℝ) (v : I) (δ : ℝ)
    (stoch : ∀ i, valid (P i)) (hit : ∀ i, δ ≤ P i v)
    (f : I → ℝ) (a b : ℝ) (rng : ∀ i, a≤f i ∧ f i≤b) (i j : I) :
    avg (P i) f-avg (P j) f ≤ (1-δ)*(b-a) := by
  have point (k : I) : a+δ*(f v-a) ≤ avg (P k) f ∧
        avg (P k) f ≤ b-δ*(b-f v) := by
    have p := (stoch k).1
    have z := (stoch k).2
    have lower : P k v*(f v-a) ≤ ∑ l, P k l*(f l-a) :=
      single_le_sum (f:=fun l => P k l*(f l-a))
        (fun l _ => mul_nonneg (p l) (sub_nonneg.mpr (rng l).1)) (mem_univ v)
    have upper : P k v*(b-f v) ≤ ∑ l, P k l*(b-f l) :=
      single_le_sum (f:=fun l => P k l*(b-f l))
        (fun l _ => mul_nonneg (p l) (sub_nonneg.mpr (rng l).2)) (mem_univ v)
    simp only [mul_sub,sum_sub_distrib,←sum_mul,z,one_mul] at lower upper
    unfold avg
    constructor
    · linarith [mul_le_mul_of_nonneg_right (hit k) (sub_nonneg.mpr (rng v).1)]
    · linarith [mul_le_mul_of_nonneg_right (hit k) (sub_nonneg.mpr (rng v).2)]
  linarith [(point i).2,(point j).1]
end

#print axioms swap
#print axioms signed
#print axioms identity
#print axioms contraction
end
end Limit190
