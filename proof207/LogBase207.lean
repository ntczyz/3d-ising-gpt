import Relation207

namespace Joint207
open Finset
open scoped BigOperators
noncomputable section

variable {E I J : Type} [Field E] [CharZero E] [Fintype I] [Fintype J]

/-- The base field is closed under differentiation, the derivatives of
    the primitives are in it, and no nontrivial constant combination
    is the derivative of a base-field element. -/
structure Primitives (E J : Type) [Field E] [CharZero E] [Fintype J] where
  f : Flow E
  K : Subfield E
  x : J → E
  stable : ∀ a ∈ K, f.d a ∈ K
  inside : ∀ j, f.d (x j) ∈ K
  noLine : ∀ b ∈ K, ∀ a : J → E, (∀ j, f.d (a j) = 0) →
    f.d b + ∑ j, a j * f.d (x j) = 0 → ∀ j, a j = 0

/-- A finite family differentiated by a strictly degree-lowering matrix.
    The coefficients N are nonnegative integer multiplicities. -/
structure Steps (P : Primitives E J) (I : Type) [Fintype I] where
  v : I → E
  deg : I → ℕ
  base : ∃ o, v o = 1 ∧ ∀ i, deg i = 0 → i = o
  N : I → I → J → ℕ
  below : ∀ i k j, N i k j ≠ 0 → deg i = deg k + 1
  witness : ∀ i, 0 < deg i → ∃ k j, N i k j ≠ 0 ∧ ∀ t, N t k j ≠ 0 → t = i
  chain : ∀ i, P.f.d (v i) = ∑ k, ∑ j, ((N i k j : E) * P.f.d (P.x j)) * v k

namespace Steps
variable {P : Primitives E J} (U : Steps P I)
def atMost (c : I → E) (n : ℕ) := ∀ i, n < U.deg i → c i = 0
def eval (c : I → E) := ∑ i, c i * U.v i
def partialSum (c : I → E) (k : I) (j : J) :=
  ∑ i, c i * (U.N i k j : E)
def diff (c : I → E) (k : I) :=
  P.f.d (c k) + ∑ j, U.partialSum c k j * P.f.d (P.x j)

theorem chain_rule (c : I → E) : P.f.d (U.eval c) = U.eval (U.diff c) := by
  unfold eval
  rw [map_sum]
  simp only [P.f.rule,U.chain,diff,add_mul,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [partialSum,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem closed {c : I → E} (hc : ∀ i, c i ∈ P.K) :
    ∀ k, U.diff c k ∈ P.K := by
  intro k
  have natmem (n : ℕ) : (n : E) ∈ P.K := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact P.K.zero_mem
    | succ n ih => rw [Nat.cast_succ]; exact P.K.add_mem ih P.K.one_mem
  refine P.K.add_mem (P.stable _ (hc k)) (P.K.sum_mem (fun j _ => ?_))
  exact P.K.mul_mem (P.K.sum_mem (fun i _ => P.K.mul_mem (hc i) (natmem _)))
    (P.inside j)

theorem top {c : I → E} {n : ℕ} (hc : U.atMost c n) {k : I} (hk : n ≤ U.deg k) :
    U.diff c k = P.f.d (c k) := by
  have hz (j : J) : U.partialSum c k j = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : U.N i k j = 0
    · rw [h,Nat.cast_zero,mul_zero]
    have hg := U.below i k j h
    rw [hc i (by omega),zero_mul]
  simp [diff,hz]

theorem bound {c : I → E} {n : ℕ} (hc : U.atMost c n) :
    U.atMost (U.diff c) n := by
  intro i hi
  rw [U.top hc hi.le,hc i hi,map_zero]

theorem rigid {c : I → E} {n : ℕ}
    (ha : ∀ i, c i ∈ P.K) (hc : U.atMost c n)
    (h : ∀ i, U.diff c i = 0) (i : I) (hi : U.deg i = n) (hn : 0 < n) : c i = 0 := by
  classical
  obtain ⟨k,j,hk,hj⟩ := U.witness i (by omega)
  have de := U.below i k j hk
  have g (l : J) : P.f.d (U.partialSum c k l) = 0 := by
    unfold partialSum
    rw [map_sum]
    apply sum_eq_zero
    intro t _
    by_cases a : U.N t k l = 0
    · rw [a,Nat.cast_zero,mul_zero,map_zero]
    have b := U.below t k l a
    have z := h t
    rw [U.top hc (by omega : n ≤ U.deg t)] at z
    rw [mul_comm,←nsmul_eq_mul,map_nsmul,z,smul_zero]
  have z := P.noLine (c k) (ha k) (U.partialSum c k) g (h k) j
  unfold partialSum at z
  rw [sum_eq_single i] at z
  · exact (mul_eq_zero.mp z).resolve_right (by exact_mod_cast hk)
  · intro t _ ne
    have hn' : U.N t k j = 0 := by
      by_contra bad
      exact ne (hj t bad)
    rw [hn',Nat.cast_zero,mul_zero]
  · simp

#print axioms chain_rule
#print axioms closed
#print axioms top
#print axioms rigid
end Steps
end
end Joint207
