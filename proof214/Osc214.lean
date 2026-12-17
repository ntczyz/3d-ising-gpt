import Bridge202

namespace Boundary214
open Finset Dirichlet202 Bridge202
open scoped ComplexConjugate
noncomputable section

theorem move (a b : ℂ) (t : ℝ) (ht : 0 < t) :
    |Complex.normSq (a+b)-Complex.normSq a| ≤
      t*Complex.normSq a+(1+1/t)*Complex.normSq b := by
  have hh := abs_le.mp (Complex.abs_re_le_abs (a * conj b))
  rw [map_mul,Complex.abs_conj] at hh
  rw [Complex.normSq_add,←Complex.sq_abs,←Complex.sq_abs,abs_le]
  have young : 2*Complex.abs a*Complex.abs b ≤ t*Complex.abs a^2+(1/t)*Complex.abs b^2 := by
    field_simp
    rw [le_div_iff ht]
    nlinarith [sq_nonneg (t*Complex.abs a-Complex.abs b)]
  constructor <;> nlinarith [sq_nonneg (Complex.abs b)]

theorem split_sum (n d : ℕ) (z : ℂ) : A z (n+d) = A z n + z^n*A z d := by
  simp only [A,sum_range_add,pow_add,mul_sum]

theorem oscil (n d : ℕ) (z : ℂ) (t : ℝ) (hu : Complex.abs z = 1) (ht : 0 < t) :
    |Complex.normSq (A z (n+d)) - Complex.normSq (A z n)| ≤
      t*Complex.normSq (A z n)+(1+1/t)*Complex.normSq (A z d) := by
  have h := move (A z n) (z^n*A z d) t ht
  rw [Complex.normSq_mul,←Complex.sq_abs (z^n),Complex.abs_pow,hu,one_pow,one_pow,one_mul] at h
  rwa [split_sum]

variable {I : Type*} (E : Finset I) (w : I → ℝ) (z : I → ℂ)

theorem size_B (n : ℕ) :
    (n:ℝ)*B E w z n = ∑ i ∈ E,w i*Complex.normSq (A (z i) n) := by
  by_cases hn : n = 0
  · simp [hn,A]
  rw [B,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [H,mul_left_comm,mul_div_cancel₀ _ (by exact_mod_cast hn : (n:ℝ)≠0)]

theorem mean_move (n d : ℕ) (t : ℝ) (h : ∀ i∈E,Complex.abs (z i)=1)
    (hw : ∀ i∈E,0≤w i) (ht : 0<t) :
    |↑(n+d)*B E w z (n+d)-n*B E w z n| ≤
      t*(n*B E w z n)+(1+1/t)*(d*B E w z d) := by
  rw [size_B,size_B,size_B,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  apply sum_le_sum
  intro i hi
  rw [←mul_sub,abs_mul,abs_of_nonneg (hw i hi),mul_left_comm t,
    mul_left_comm (1+1/t),←mul_add]
  exact mul_le_mul_of_nonneg_left (oscil n d _ t (h i hi) ht) (hw i hi)

theorem two_sided (D : ℕ → ℝ) (h : ∀ i,0 ≤ D i ∧ D i ≤ 3)
    (h2 : ∀ m d : ℕ, ∀ t : ℝ, 0 < t →
      |↑(m+d)*D (m+d)-↑m*D m| ≤ t*(m*D m)+(1+1/t)*(d*D d))
    (n N : ℕ) (t : ℝ) (ht : 0<t) :
    |↑n*D n-↑N*D N| ≤ 3*t*N+3*(1+1/t)*|(n:ℝ)-N| := by
  have aux (m d : ℕ) (hm : m ≤ N) :
      |↑(m+d)*D (m+d)-↑m*D m| ≤ 3*t*N+3*(1+1/t)*d := by
    have a : (m:ℝ)*D m ≤ N*(3:ℝ) :=
      mul_le_mul (by exact_mod_cast hm) (h m).2 (h m).1 (by positivity)
    have b := mul_le_mul_of_nonneg_left (h d).2 (Nat.cast_nonneg (α:=ℝ) d)
    apply (h2 m d t ht).trans
    linarith only [mul_le_mul_of_nonneg_left a ht.le,
      mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1+1/t)]
  rcases le_total N n with hn|hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    simpa using aux N d le_rfl
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [abs_sub_comm,abs_sub_comm (n:ℝ),Nat.cast_add,add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    simpa using aux n d hn

theorem localMod (x y B C t : ℝ) (hX : 1 ≤ x) (ht : 0<t) (u : t ≤ 1)
    (hc : 0 ≤ C ∧ C ≤ 3) (distance : |y-x| ≤ t^2*x)
    (osc : |y*C-x*B| ≤ 3*t*x+3*(1+1/t)*|y-x|) : |C-B| ≤ 12*t := by
  have xp : 0 < x := by linarith
  have h1 := mul_le_mul_of_nonneg_left distance (by positivity : 0 ≤ 3*(1+1/t))
  have h2 : 3*(1+1/t)*(t^2*x) = 3*t^2*x+3*t*x := by field_simp; ring
  have h3 : t^2*x ≤ t*x := mul_le_mul_of_nonneg_right (by nlinarith) xp.le
  have h4 : |(y-x)*C| ≤ t^2*x*3 := by
    rw [abs_mul,abs_of_nonneg hc.1]
    exact mul_le_mul distance hc.2 hc.1 (by positivity)
  apply le_of_mul_le_mul_left _ xp
  rw [←abs_of_pos xp,←abs_mul,abs_of_pos xp]
  rw [abs_le] at osc h4 ⊢
  constructor <;> linarith

#print axioms move
#print axioms split_sum
#print axioms oscil
#print axioms size_B
#print axioms mean_move
#print axioms two_sided
#print axioms localMod
end
end Boundary214
