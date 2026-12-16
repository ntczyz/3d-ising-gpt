import Derivation207

namespace Joint207
open Finset Grade194 Reduce194
open scoped BigOperators
noncomputable section
variable {E : Type} [Field E] [CharZero E]

/-- A polynomial relation after evaluating its coefficients. Requiring
    the evaluated leading coefficient to be nonzero is essential. -/
structure Rel (xs : List E) (u : E) (d : ℕ) where
  c : ℕ → E
  k : ℕ
  coeff : ∀ i ≤ d, c i ∈ (base ℚ xs).atN k
  lead : c d ≠ 0
  root : ∑ i ∈ range (d+1), c i * u^i = 0

def Dep (xs : List E) (x : E) := ∃ d, Nonempty (Rel xs x d)

theorem times {U : Submodule ℚ E} {x : E} (hx : x ∈ U) (n : ℕ) : n • x ∈ U := by
  induction n with
  | zero => rw [zero_smul]; exact U.zero_mem
  | succ n ih => rw [succ_nsmul]; exact U.add_mem ih hx

namespace Rel
variable {xs : List E} {x : E} {d : ℕ}

theorem positive (P : Rel xs x d) : 0 < d := by
  by_contra! hn
  obtain rfl : d = 0 := by omega
  have e := P.root
  exact P.lead (by simpa using e)

def slope (P : Rel xs x d) := ∑ i ∈ range d, ((i+1:ℕ) • P.c (i+1)) * x^i

theorem separable (h : Dep xs x) :
    ∃ d, ∃ P : Rel xs x d, P.slope ≠ 0 := by
  classical
  unfold Dep at h
  let d := Nat.find h
  obtain ⟨P⟩ := Nat.find_spec h
  refine ⟨d,P,?_⟩
  intro e
  have hd : 0 < d := P.positive
  apply Nat.find_min h (m := d-1) (by change d-1 < d; omega)
  refine ⟨⟨fun i => (i+1:ℕ) • P.c (i+1),P.k,?_,?_,?_⟩⟩
  · intro i hi
    exact times (P.coeff (i+1) (by change i+1 ≤ d; omega)) (i+1)
  · dsimp only
    rw [show d-1+1=d by omega,nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hd)) P.lead
  · rw [Nat.sub_add_cancel hd]
    exact e

variable (P : Rel xs x d)

def gate (r : ℕ) (hd : d ≤ r) (hk : P.k ≤ r) : Gate (base ℚ xs) x r where
  e := d
  pos := P.positive
  degree := hd
  a := P.c d
  ne := P.lead
  ca := (base ℚ xs).mono hk (P.coeff _ le_rfl)
  r := fun i => -P.c i.val
  cr := fun i => (base ℚ xs).mono hk (Submodule.neg_mem _ (P.coeff _ i.isLt.le))
  eq := by
    have e := P.root
    rw [sum_range_succ,add_comm,add_eq_zero_iff_eq_neg] at e
    rw [Fin.sum_univ_eq_sum_range (fun i => -P.c i*x^i)]
    simpa only [neg_mul,sum_neg_distrib] using e

def drift (f : Flow E) := ∑ i ∈ range (d+1), f.d (P.c i) * x^i

end Rel

namespace Flow
variable (f : Flow E)

theorem dpow (x : E) (i : ℕ) : f.d (x^(i+1)) = (i+1:ℕ) • (x^i * f.d x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ _ (i+1),f.rule,ih]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
end Flow

namespace Rel
variable {xs : List E} {x : E} {d : ℕ} (P : Rel xs x d)

theorem chain (f : Flow E) : P.drift f + P.slope * f.d x = 0 := by
  have h := congrArg f.d P.root
  rw [map_zero,map_sum] at h
  simp only [f.rule,sum_add_distrib] at h
  unfold drift slope
  rw [sum_mul]
  rw [sum_range_succ' (fun i => P.c i * f.d (x^i)),pow_zero,f.d_one,mul_zero,add_zero] at h
  convert h using 2
  apply sum_congr rfl
  intro i _
  rw [f.dpow]
  simp only [nsmul_eq_mul]
  ring

#print axioms positive
#print axioms separable
#print axioms gate
#print axioms Flow.dpow
#print axioms chain
end Rel
end
end Joint207
