import Words155Cone

/-! A Perron comparison using only traces, with arbitrary fixed prefactor
and an unbounded set of exponents. No spectral theorem is needed. -/
open Finset Mirror150 Words155
open scoped Matrix BigOperators
noncomputable section
namespace Words156
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable {A : Sq X} {h : X → ℝ} {B : Sq Y} {v : Y → ℝ} {a α β : ℝ}

theorem nonneg (p : ∀ i j,0<A i j) (k : ℕ) (i j : X) : 0≤(A^k) i j := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg (fun y _ => mul_nonneg (ih y) (p y j).le)

theorem row_power (u : Pair A h α) (k : ℕ) (i : X) :
    ∑ j,(A^k) i j*h j=α^k*h i := by
  have e : A *ᵥ h=α • h := funext u.eigen
  have f : A^k *ᵥ h=α^k • h := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',←Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,e,smul_smul,pow_succ]
  exact congrFun f i

theorem upper (p : ∀ i j,0<A i j) (u : Pair A h α) (k : ℕ) :
    Matrix.trace (A^k) ≤ Fintype.card X * α^k := by
  rw [Matrix.trace,←card_univ,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i _
  apply le_of_mul_le_mul_right _ (u.pos i)
  rw [←row_power u k i]
  exact single_le_sum (s:=univ) (f:=fun j => (A^k) i j*h j)
    (fun j _ => mul_nonneg (nonneg p k i j) (u.pos _).le) (mem_univ _)

theorem lower (p : ∀ i j,0<A i j) (u : Pair A h α) :
    ∃ r : ℝ,0<r ∧ ∀ k : ℕ,1≤k → r * α^k ≤ Matrix.trace (A^k) := by
  let o := Classical.arbitrary X
  obtain ⟨r,rp,_,atom⟩ := lower_atom u p o
  refine ⟨r,rp,fun k hk => le_trans ?_ (single_le_sum (s:=univ)
    (f:=fun i => (A^k) i i) (fun i _ => nonneg p k i i) (mem_univ o))⟩
  cases k with
  | zero => omega
  | succ k =>
    apply le_of_mul_le_mul_right _ (u.pos o)
    dsimp only
    rw [pow_succ,pow_succ,Matrix.mul_apply,sum_mul,
      show r*(α^k*α)*h o=r*α*(α^k*h o) by ring,←row_power u,mul_sum]
    apply sum_le_sum
    intro j _
    convert mul_le_mul_of_nonneg_left (atom j) (nonneg p k o j) using 1 <;> ring

theorem power_compare {x y r C : ℝ} (yp : 0<y) (rp : 0<r)
    (le : ∀ n : ℕ,∃ k : ℕ,n≤k ∧ r*x^k ≤ C*y^k) : x≤y := by
  by_contra! bad
  have gt : 1<x/y := (one_lt_div yp).mpr bad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/r) gt
  obtain ⟨k,hk,f⟩ := le n
  have z := hn.trans_le (pow_le_pow_right gt.le hk)
  rw [div_pow,div_lt_div_iff rp (pow_pos yp k)] at z
  linarith only [z,f]

theorem sparse (p : ∀ i j,0<A i j) (q : ∀ i j,0<B i j)
    (u : Pair A h α) (w : Pair B v β) (ap : 0<a) {C : ℝ} (cp : 0≤C)
    (le : ∀ n : ℕ,∃ k : ℕ,n≤k ∧ Matrix.trace (B^k) ≤ C*a^k*Matrix.trace (A^k)) :
    β ≤ a*α := by
  obtain ⟨r,rp,g⟩ := lower q w
  apply power_compare (C:=C*Fintype.card X) (mul_pos ap u.ap) rp
  intro n
  obtain ⟨k,hk,e⟩ := le (n+1)
  refine ⟨k,by omega,(g k (by omega)).trans (e.trans ?_)⟩
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_left (upper p u k) (mul_nonneg cp (pow_pos ap k).le)
    using 1
  ring

theorem compare (p : ∀ i j,0<A i j) (q : ∀ i j,0<B i j)
    (u : Pair A h α) (w : Pair B v β) (ap : 0<a)
    (le : ∀ k : ℕ,1≤k → Matrix.trace (B^k) ≤ a^k*Matrix.trace (A^k)) :
    β ≤ a*α :=
  sparse p q u w ap zero_le_one (fun n => ⟨n+1,by omega,by rw [one_mul];exact le _ (by omega)⟩)

theorem trace_iff (p : ∀ i j,0<A i j) (q : ∀ i j,0<B i j)
    (u : Pair A h α) (w : Pair B v β) (ap : 0<a) :
    β ≤ a*α ↔ ∃ C : ℝ,0≤C ∧
      ∀ k : ℕ,1≤k → Matrix.trace (B^k) ≤ C*a^k*Matrix.trace (A^k) := by
  constructor
  · intro e
    obtain ⟨r,rp,g⟩ := lower p u
    refine ⟨Fintype.card Y / r,by positivity,fun k hk => (upper q w k).trans ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left w.ap.le e k)
      (Nat.cast_nonneg _)) ?_
    rw [mul_pow]
    convert mul_le_mul_of_nonneg_left (g k hk)
      (show 0≤(Fintype.card Y:ℝ)/r*a^k by positivity) using 1
    field_simp
    ring
  · rintro ⟨C,cp,f⟩
    exact sparse p q u w ap cp (fun n => ⟨n+1,by omega,f _ (by omega)⟩)

#print axioms upper
#print axioms lower
#print axioms sparse
#print axioms compare
#print axioms trace_iff
end Words156
