import Speed178Freeze
namespace Speed178
open Growth148 MovingPole148 PowerSeries Real Finset
open scoped BigOperators
noncomputable section
variable {a b : ℕ → ℝ}

theorem shifted_pow {A B : ℝ} (pos : 0<A) (gap : B<A)
    (h : Moment a) (g : Moment b) (M : ℕ)
    (ha : ∀ n ≥ M, A*(n:ℝ)^3 ≤ Real.log (a n))
    (hb : ∀ n ≥ M, Real.log (b n) ≤ B*(n:ℝ)^3)
    (j L : ℕ) : ∃ N : ℕ, ∀ n ≥ N, (n:ℝ)^j*b n ≤ a (n-L) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((j:ℝ)+3*A*(L:ℝ))/(A-B))
  refine ⟨k+M+L+1,?_⟩
  intro n hn
  have nl : L≤n := by omega
  have big : (j:ℝ)+3*A*(L:ℝ) < (n:ℝ)*(A-B) :=
    (div_lt_iff (by linarith : 0<A-B)).mp
      (hk.trans_le (Nat.cast_le.mpr (show k≤n by omega)))
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have np : (0:ℝ)<n := by linarith
  have order : (L:ℝ) ≤ n := Nat.cast_le.mpr nl
  have expand : (n:ℝ)^3 - 3*L*(n:ℝ)^2 ≤ ((n:ℝ)-L)^3 := by
    linarith only [mul_nonneg (sq_nonneg (L:ℝ))
      (show 0≤3*(n:ℝ)-L by linarith)]
  have ll := ha (n-L) (by omega)
  rw [Nat.cast_sub nl] at ll
  apply (Real.log_le_log_iff (mul_pos (pow_pos np j) (g.pos n)) (h.pos _)).mp
  rw [Real.log_mul (pow_pos np j).ne' (g.pos n).ne',Real.log_pow]
  have ln : Real.log (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [Real.log_le_sub_one_of_pos np]
  linarith only [mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α:=ℝ) j),
    mul_lt_mul_of_pos_right big (pow_pos np 2),mul_le_mul_of_nonneg_left expand pos.le,
    hb n (by omega),ll]

theorem slower_jet {A B : ℝ} (pos : 0<A) (gap : B<A)
    (h : Moment a) (g : Moment b) (M : ℕ)
    (ha : ∀ n ≥ M, A*(n:ℝ)^3 ≤ Real.log (a n))
    (hb : ∀ n ≥ M, Real.log (b n) ≤ B*(n:ℝ)^3)
    {J : Type*} (s : J → ℕ) (j : J) : slower a (jets b s j) := by
  intro L
  obtain ⟨N,t⟩ := shifted_pow pos gap h g M ha hb (s j) L
  let v := fun n : ℕ => (n:ℝ)^(s j)*b n
  have nn (n) : 0 ≤ v n := mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (g.pos n).le
  have z : 0 ≤ ∑ n ∈ range N,v n := sum_nonneg (fun n _ => nn n)
  refine ⟨1+∑ n ∈ range N,v n,by positivity,?_⟩
  intro n
  rw [jets,coeff_mk,abs_of_nonneg (nn n)]
  by_cases q : N≤n
  · exact (t n q).trans (le_mul_of_one_le_left (h.pos _).le (by linarith))
  · have e : v n ≤ ∑ i ∈ range N,v i :=
      single_le_sum (fun i _ => nn i) (mem_range.mpr (by omega))
    apply le_trans e
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (one_le h _))

theorem joint {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B D : ℝ} (pos : 0<A) (gap : B<A) (bp : 0<D)
    (h : Moment a) (g : Moment b) (M : ℕ)
    (ha : ∀ n ≥ M, A*(n:ℝ)^3 ≤ Real.log (a n))
    (hb : ∀ n ≥ M, Real.log (b n) ≤ B*(n:ℝ)^3)
    (lb : ∀ n ≥ M, D*(n:ℝ)^3 ≤ Real.log (b n))
    (r : I → ℕ) (s : J → ℕ) (ri : Function.Injective r) (si : Function.Injective s)
    (p : Relation (I ⊕ J)) (hp : bounded p)
    (v : I → Series) (hv : ∀ i,bounded (I:=J) (.con (v i)))
    (w : J → Series) (nz : ev (Sum.elim v w) p ≠ 0) :
    ev (Sum.elim (jets a r) (jets b s)) p ≠ 0 := by
  apply pair_free h g r s ri si pos bp M M _ _ (slower_jet pos gap h g M ha hb s) p hp v hv w nz
  · intro n hn
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left (Nat.cast_nonneg n)
      (Nat.cast_le.mpr (show n≤2*n by omega)) 3) pos.le) (ha _ (by omega))
  · intro n hn
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left (Nat.cast_nonneg n)
      (Nat.cast_le.mpr (show n≤2*n by omega)) 3) bp.le) (lb _ (by omega))

#print axioms shifted_pow
#print axioms slower_jet
#print axioms joint
end
end Speed178
