import Flip156Match
open Finset Tile148 Pauli149 Bridge155 Corner155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip156
universe w
variable {I : Type w} [Fintype I] [DecidableEq I]
local notation "U" => Config I

theorem Dom.iterate (t : ℝ) (ht : 0≤t) (lt : t≤1) {F : Finset (I × I)}
    {c : U} {m : ℕ} (h : Packing c F univ m) (n k : ℕ)
    {X : Type w} [Grid X] {u v : X → Line U (n+1)} (hu : Lin u) (hv : Lin v) :
    Dom (fun x => low t^(m*(k+1))*(Corner156.dressed t F plus (n+1)^(k+1)) (u x) (v x))
        (fun x => high t^(m*(k+1))*(Corner156.dressed t F c (n+1)^(k+1)) (u x) (v x)) := by
  induction k generalizing X with
  | zero =>
    simp only [Nat.zero_add,pow_one,Nat.mul_one]
    exact Dom.dressed t ht lt h hu hv
  | succ k ih =>
    have mid : Lin (fun x : X × Line U (n+1) => x.2) := Lin.right
    have d := Dom.sum (Dom.mul (ih hu.left mid) (Dom.dressed t ht lt h mid hv.left))
    have e (r : ℝ) (B : Mirror150.Sq (Line U (n+1))) (x : X) :
        (∑ y,r^(m*(k+1))*(B^(k+1)) (u x) y * (r^m*B y (v x))) =
          r^(m*(k+1+1))*(B^(k+1+1)) (u x) (v x) := by
      rw [Nat.mul_add m (k+1) 1,Nat.mul_one,pow_add r (m*(k+1)) m,pow_succ B (k+1),
        Matrix.mul_apply,mul_sum]
      apply sum_congr rfl
      intro y _
      exact mul_mul_mul_comm _ _ _ _
    simpa only [e] using d

theorem trace_pack (t : ℝ) (ht : 0≤t) (lt : t≤1) {F : Finset (I × I)}
    {c : U} {m : ℕ} (h : Packing c F univ m) (n k : ℕ) :
    |high t^(m*(k+1))*Matrix.trace ((dressed t F c (n+1))^(k+1))| ≤
      low t^(m*(k+1))*Matrix.trace ((dressed t F plus (n+1))^(k+1)) := by
  have id : Lin (fun x : Line U (n+1) => x) := fun _ _ => rfl
  simpa only [Matrix.trace,Matrix.diag,mul_sum] using
    (Dom.iterate t ht lt h n k id id).total

theorem trace_edge (t : ℝ) (ht : 0≤t) (lt : t≤1) (F : Finset (I × I))
    (c : U) (e : I × I) (he : e∈F) (hc : c e.1≠c e.2) (n k : ℕ) :
    Matrix.trace ((dressed t F c (n+1))^(k+1)) ≤
      (low t/high t)^(k+1)*Matrix.trace ((dressed t F plus (n+1))^(k+1)) := by
  have h := trace_pack t ht lt (pack_one F c e he hc) n k
  rw [Nat.one_mul] at h
  rw [div_pow,div_mul_eq_mul_div,le_div_iff (pow_pos (high_pos ht) _),mul_comm]
  exact (le_abs_self _).trans h

#print axioms trace_pack
#print axioms trace_edge
end Flip156
