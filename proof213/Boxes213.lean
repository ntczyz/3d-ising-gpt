import Light213
import Mathlib.Data.Fintype.BigOperators

namespace Sparse213
open Finset

/-- In coordinates translated to put the chosen planes at 0 mod b,
    a forward edge ending off the planes cannot change the coarse index. -/
theorem cycleStep (x b L : ℕ) (hb : 0 < b) (h : x < L)
    (hn : ((x+1)%L)%b ≠ 0) : ((x+1)%L)/b = x/b := by
  have hh : x+1 < L := by
    by_contra he
    have hh : x+1 = L := by omega
    simp [hh] at hn
  rw [Nat.mod_eq_of_lt hh] at hn ⊢
  have p := Nat.div_add_mod (x+1) b
  have r := Nat.mod_lt (x+1) hb
  symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.succ_mul, Nat.mul_comm _ b]
    omega

theorem sameBox (p q : Fin 3 → ℕ) (b L : ℕ) (hp : ∀ i, p i < L)
    (hq : ∀ i, q i % b ≠ 0) (hedge : ∀ i, q i=p i ∨ q i=(p i+1)%L) (hb : 0<b) :
    (fun i => q i / b) = (fun i => p i / b) := by
  funext i
  rcases hedge i with e | e
  · exact congrArg (fun t => t/b) e
  · rw [e]
    exact cycleStep _ _ _ hb (hp i) (e ▸ hq i)

theorem axisSplit (a c b : ℕ) (next : b=a+1) (off : b ≠ c) :
    b < c ↔ a < c := by omega

section
variable {ι E R : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [CommSemiring R]
  {C : ι → Type} [∀ i, Fintype (C i)]

/-- The interaction on a fixed seam has no free input from a second box.
    Each factor is charged exactly once to its owner. -/
theorem owners (o : E → ι) (A : ∀ i, E → C i → R)
    (g : ∀ i, C i) :
    (∏ e : E, A (o e) e (g (o e))) =
      ∏ i, ∏ e ∈ univ.filter (fun e => o e = i), A i e (g i) := by
  rw [← prod_fiberwise univ o (fun e => A (o e) e (g (o e)))]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro e he
  rw [(mem_filter.mp he).2]

/-- R can store a whole histogram as a polynomial, or a dyadic residue. -/
theorem contract (o : E → ι) (A : ∀ i, E → C i → R) (fixed : R) :
    (∑ g : ∀ i, C i, fixed * ∏ e : E, A (o e) e (g (o e))) =
      fixed * ∏ i, ∑ x : C i, ∏ e ∈ univ.filter (fun e => o e = i), A i e x := by
  simp_rw [owners o A]
  rw [← mul_sum, prod_univ_sum, Fintype.piFinset_univ]

end

#print axioms cycleStep
#print axioms sameBox
#print axioms axisSplit
#print axioms owners
#print axioms contract
end Sparse213
