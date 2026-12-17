import Light213
import Mathlib.Tactic.Ring

namespace Sparse213
open Finset

def wire (Q n : ℕ) (a : ℕ → ℕ) := ∑ j ∈ range n, a j * Q^j

theorem lowBound {Q : ℕ} (n : ℕ) (a : ℕ → ℕ)
    (h : ∀ i < n, a i < Q) : wire Q n a < Q^n := by
  induction n with
  | zero => simp [wire]
  | succ n ih =>
    have t := ih (fun i hi => h i (by omega))
    have w := Nat.mul_le_mul_right (Q^n) (show a n+1 ≤ Q from h n (by omega))
    rw [Nat.add_mul,one_mul] at w
    rw [wire, sum_range_succ, pow_succ, mul_comm (Q^n)]
    change wire Q n a + a n * Q^n < Q * Q^n
    omega

theorem digitPayload {Q : ℕ} (n : ℕ) (a : ℕ → ℕ) (hQ : 0 < Q)
    (h : ∀ j < n, a j < Q) (i : ℕ) (hi : i < n) (c : ℕ) :
    ((wire Q n a + Q^n * c)/Q^i)%Q = a i := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from hi)
  have split : wire Q n a + Q^n * c =
      wire Q i a + Q^i * (a i + Q * ((∑ j ∈ range k, a (i+1+j)*Q^j) + Q^k*c)) := by
    rw [hk,wire,sum_range_add,sum_range_succ,wire]
    simp only [pow_add,pow_one,mul_sum]
    simp_rw [show ∀ j, a (i+1+j) * (Q^i*Q*Q^j) =
      Q^i*(Q*(a (i+1+j)*Q^j)) from fun j => by ring]
    rw [← mul_sum,← mul_sum]
    ring
  rw [split,Nat.add_mul_div_left _ _ (Nat.one_le_pow i Q hQ),
    Nat.div_eq_of_lt (lowBound i a (Q:=Q) (fun j hj => h j (by omega))),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i hi)]

theorem injectMarks {a b c d B : ℕ} (hb : b < B) (hd : d < B)
    (e : B*a+b=B*c+d) : a=c ∧ b=d := by
  have r := congrArg (fun x => x%B) e
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at r
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < B)
    (Nat.add_right_cancel (show B*a+b=B*c+b by omega)), r⟩

theorem degreeBound {N k d : ℕ} (hd : d ≤ 3*k) :
    (3*N+1)*k+d < (3*N+1)*(N+1) ↔ k ≤ N := by
  constructor
  · intro h
    by_contra g
    have t := Nat.mul_le_mul_left (3*N+1) (show N+1 ≤ k by omega)
    omega
  · intro h
    have a := Nat.mul_le_mul_left (3*N+1) h
    rw [Nat.mul_succ]
    omega

variable {A : Type}

def counts (S : Finset A) (m : A → ℕ) (i : ℕ) :=
  (S.filter (fun x => m x = i)).card

theorem truncated_trace (S : Finset A) (m : A → ℕ) (Q n : ℕ) :
    ∃ c, ∑ x ∈ S, Q^(m x) = wire Q n (counts S m) + Q^n * c := by
  have hdiv : Q^n ∣ ∑ x ∈ S.filter (fun x => ¬m x < n), Q^(m x) := by
    apply dvd_sum
    intro i hi
    exact Nat.pow_dvd_pow Q (Nat.le_of_not_lt (mem_filter.mp hi).2)
  obtain ⟨c,hc⟩ := hdiv
  refine ⟨c, ?_⟩
  rw [← sum_filter_add_sum_filter_not S (fun x => m x < n), hc]
  congr 1
  have eq := sum_fiberwise_eq_sum_filter S (range n) m (fun x => Q^(m x))
  simp only [mem_range] at eq
  rw [← eq,wire]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _x ∈ S.filter (fun x => m x = j), Q^j := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by simp [counts]

theorem recover (S : Finset A) (m : A → ℕ) {Q n : ℕ} (hQ : 0 < Q)
    (h : ∀ j < n, counts S m j < Q) (i : ℕ) (hi : i < n) :
    (((∑ x ∈ S, Q^(m x)) % Q^n)/Q^i)%Q = counts S m i := by
  obtain ⟨c,hc⟩ := truncated_trace S m Q n
  rw [hc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lowBound n (counts S m) h)]
  simpa using digitPayload n (counts S m) hQ h i hi 0

#print axioms lowBound
#print axioms digitPayload
#print axioms injectMarks
#print axioms degreeBound
#print axioms truncated_trace
#print axioms recover
end Sparse213
