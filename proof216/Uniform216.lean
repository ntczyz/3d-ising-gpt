import Step216
namespace AllOrders216
noncomputable section

theorem dampingPower (x t : ℝ) (k n m : ℕ) (l : 0 ≤ x) (q : 0 ≤ t)
    (b : t≤1) (c : t*(1+x^3)≤1) (u : k≤32*n) (v : 3*n≤m) :
    (k*x^3)^2*t^m≤32^2 ∧ (k*x^3)^3*t^m≤32^3 := by
  have z : 0 ≤ x^3 := by positivity
  have a : (n:ℝ)*x^3 ≤ (1+x^3)^n := by
    linarith only [one_add_mul_le_pow (show -2≤x^3 by linarith) n]
  have w : (k:ℝ) ≤ 32*n := by exact_mod_cast u
  have f : (k:ℝ)*x^3*t^n≤32 := by
    calc
      _ ≤ 32*((1+x^3)^n*t^n) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [mul_le_mul_of_nonneg_right w z,a]) (by positivity)
      _ ≤ 32 := by
        rw [←mul_pow,mul_comm (1+x^3)]
        exact mul_le_of_le_one_right (by norm_num) (pow_le_one n (by positivity) c)
  have j (i : ℕ) (e : n*i≤m) : (k*x^3)^i*t^m≤32^i := by
    apply le_trans _ (pow_le_pow_left (by positivity) f i)
    rw [mul_pow _ (t^n),←pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q b e) (by positivity)
  exact ⟨j 2 (by omega),j 3 (by omega)⟩

theorem decay (x t : ℝ) (k m : ℕ) (l : 0≤x) (u : x≤1) (q : 0≤t) (b : t≤1)
    (c : t*(1+x^3)≤1) (v : (k-9)/2≤m) :
    (k*x^3)^2*t^m≤32^2 ∧ (k*x^3)^3*t^m≤32^3 := by
  by_cases h : k≤32
  · have j : (k:ℝ)*x^3 ≤ 32 :=
      (mul_le_of_le_one_right (Nat.cast_nonneg k) (pow_le_one _ l u)).trans
        (by exact_mod_cast h)
    have r (i : ℕ) : (k*x^3)^i*t^m≤32^i :=
      (mul_le_of_le_one_right (by positivity) (pow_le_one _ q b)).trans
        (pow_le_pow_left (by positivity) j _)
    exact ⟨r 2,r 3⟩
  exact dampingPower _ _ _ (k/16) _ l q b c (by omega) (by omega)

theorem dimerUniform (x A : ℝ) (k : ℕ) (p : 0≤x) (u : x≤1) (a : 0≤A) :
    (k:ℝ)*(336*A*(k*x^6+(k:ℝ)^2*x^10)*(up x)^((k-9)/2))≤336*A*(32^2+32^3) := by
  obtain ⟨q,b,c,_⟩ := up_bounds _ p u
  obtain ⟨i,j⟩ := decay _ _ k _ p u q b c (le_refl _)
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p u (show 9≤10 by decide))
      (show 0≤(k:ℝ)^3 by positivity))
    (pow_nonneg q ((k-9)/2))
  rw [show (k:ℝ)*(336*A*(k*x^6+(k:ℝ)^2*x^10)*(up x)^((k-9)/2)) =
    336*A*(((k:ℝ)^2*x^6+(k:ℝ)^3*x^10)*(up x)^((k-9)/2)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [i,j,w]

#print axioms dampingPower
#print axioms decay
#print axioms dimerUniform
end
end AllOrders216
