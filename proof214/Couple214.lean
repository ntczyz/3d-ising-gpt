import Tail214
import Dual214
namespace Boundary214
open Kernel202 Finset Filter
open scoped Topology
noncomputable section

def falls (U B : ℕ → ℝ) := ∀ n : ℕ, 1≤n →
  U n - U (n+1) = B (n+1)*rate ((n:ℝ)+1)

theorem endpoint (U B : ℕ → ℝ) (h : falls U B) (N m : ℕ) (hn : 1 ≤ N) :
    (∑ j ∈ range m,loss B N j) = U N-U (N+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have z := h (N+m) (by omega)
    rw [Nat.cast_add] at z
    rw [sum_range_succ,ih,loss,←Nat.add_assoc,←z]
    ring

theorem finiteMag (U B : ℕ → ℝ) (h : falls U B) (N : ℕ) (hn : 1 ≤ N) (m ε : ℝ)
    (e : ∀ n>N,|B n-m|≤ε) :
    |ordered (U N) (U (2*N)) (mass N) (mass (2*N))-m|≤ε := by
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  obtain ⟨pp,gg⟩ := twice_ratio a
  have g : 0 < mass N - mass (2*N) := by linarith
  rw [ordered,div_sub' _ _ _ g.ne',abs_div,abs_of_pos g,div_le_iff g,two_mul (N:ℕ),
    ←endpoint U B h N N hn,two_mul (N:ℝ),←tail N a N,mul_comm _ m,mul_sum,mul_sum,←sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  apply sum_le_sum
  intro i _
  have pos : 0 ≤ rate ((N:ℝ)+i+1) :=
    div_nonneg (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) i])
  rw [loss,←sub_mul,abs_mul,abs_of_nonneg pos]
  exact mul_le_mul_of_nonneg_right (e (N+i+1) (by omega)) pos

theorem united (U B : ℕ → ℝ) (h : falls U B) (N : ℕ) (hn : 1 ≤ N)
    (p m ε : ℝ) (he : 0 ≤ ε) (e : ∀ n>N,|B n-m|≤ε) (l : Tendsto U atTop (𝓝 p)) :
    |pressure (U N) (U (2*N)) (mass N) (mass (2*N))-p| ≤ ε/N ∧
    |ordered (U N) (U (2*N)) (mass N) (mass (2*N))-m|≤ε := by
  have s := finiteMag U B h N hn m ε e
  refine ⟨?_,s⟩
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have npos : 0 < (N:ℝ) := by linarith
  obtain ⟨pp,gg⟩ := twice_ratio a
  have g : 0 < mass N - mass (2*N) := by linarith
  have eq : pressure (U N) (U (2*N)) (mass N) (mass (2*N)) = U (2*N) -
      mass (2*N)*ordered (U N) (U (2*N)) (mass N) (mass (2*N)) := by
    unfold pressure ordered
    field_simp
    ring
  have hh : 1 ≤ 2*N := by omega
  have top : Tendsto (fun k : ℕ => 2*N+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k (2*N)) tendsto_id
  have d : Tendsto (fun k => ∑ j ∈ range k,loss B (2*N) j)
      atTop (𝓝 (U (2*N)-p)) := by
    simp_rw [endpoint U B h (2*N) _ hh]
    exact tendsto_const_nhds.sub (l.comp top)
  have f := tailError B (2*N) hh _ m ε d (fun i => e _ (by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat] at f
  have z : ε*mass (2*N) ≤ ε/N/2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (mass_bound (2*N) (by linarith)).2 he)
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  rw [eq]
  rw [abs_le] at s f ⊢
  constructor <;> linarith only [f,z,mul_le_mul_of_nonneg_left s.1 pp.le,
    mul_le_mul_of_nonneg_left s.2 pp.le]

#print axioms endpoint
#print axioms finiteMag
#print axioms united
end
end Boundary214
