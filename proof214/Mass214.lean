import Gap214
namespace Boundary214
open Finset
noncomputable section

theorem unit_mass (r : ℝ) (hr : 0<r) (hu : r<1) : HasSum (scale r) 1 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg hr.le] : ‖r‖ < 1)).mul_left ((1-r)^2/r)
  have t : 0 < 1-r := by linarith
  rwa [show (1-r)^2/r*(r/(1-r)^2)=1 by field_simp] at h

theorem term_mass (N n : ℕ) (hn : 1≤N) (lo : N≤n) (hi : n≤2*N) :
    1/(16*(N:ℝ)) ≤ scale (radius N) n := by
  obtain ⟨r,u,b⟩ := radius_bounds N hn
  have _p : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have q : (1:ℝ)/4 ≤ radius N ^ n := by
    apply le_trans _ (pow_le_pow_of_le_one r.le u.le hi)
    rw [mul_comm 2 N,pow_mul]
    nlinarith
  have h : (1/(2*(N:ℝ)))^2 ≤ (1-radius N)^2/radius N := by
    have a : 1-radius N=1/(2*(N:ℝ)) := by unfold radius; ring
    rw [a,le_div_iff r]
    exact mul_le_of_le_one_right (sq_nonneg _) u.le
  have k : (N:ℝ)*(1/4) ≤ n*radius N^n :=
    mul_le_mul (by exact_mod_cast lo) q (by norm_num) (by positivity)
  rw [show 1/(16*(N:ℝ))=(1/(2*(N:ℝ)))^2*((N:ℝ)*(1/4)) by field_simp; ring]
  exact mul_le_mul h k (by positivity) (by positivity)

theorem massBounds (k : ℕ) (r c : ℝ) (hl : 0<r) (hu : r<1) (hc : 0≤c) (hc1 : c≤1) :
    ∃ W, HasSum (fun n => scale r n*(bump r c n)^k) W ∧ W ≤ 1 := by
  have a := unit_mass r hl hu
  have w (n : ℕ) : 0 ≤ scale r n := by unfold scale; positivity
  have v (n : ℕ) := bump_bounds r c n hl.le hu.le hc hc1
  have h (n : ℕ) : scale r n*bump r c n^k ≤ scale r n :=
    mul_le_of_le_one_right (w n) (pow_le_one k (v n).1 (v n).2)
  have b := Summable.of_nonneg_of_le (fun n => mul_nonneg (w n) (pow_nonneg (v n).1 k))
    h a.summable
  exact ⟨_,b.hasSum,hasSum_le h b.hasSum a⟩

theorem peak_mass (N k : ℕ) (δ W : ℝ) (hN : 1≤N) (hd : 0 < δ) (h1 : δ≤1)
    (hp : HasSum (fun n => scale (radius N) n * bump (radius N) (radius N^N) n^k) W) :
    δ/96*(1-(δ/12)^2)^k ≤ W := by
  have p : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨r,u,_⟩ := radius_bounds N hN
  have l : 0 ≤ 1-(δ/12)^2 := by nlinarith
  let a := ⌊δ*N/6⌋₊
  have b : (a:ℝ) ≤ δ*N/6 := Nat.floor_le (by positivity)
  have f : δ*N/6 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have an : a ≤ N := by
    have t : (a:ℝ) ≤ N := by nlinarith
    exact_mod_cast t
  have size : δ/96 ≤ (((Icc N (N+a)).card : ℕ) : ℝ)*(1/(16*N)) := by
    rw [Nat.card_Icc,show N+a+1-N=a+1 by omega,Nat.cast_add,Nat.cast_one,
      mul_one_div,le_div_iff (by positivity)]
    linarith
  calc
    _ ≤ ∑ _ ∈ Icc N (N+a), (1/(16*(N:ℝ))) * (1-(δ/12)^2)^k := by
      rw [sum_const,nsmul_eq_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right size (pow_nonneg l k)
    _ ≤ ∑ n ∈ Icc N (N+a), scale (radius N) n * bump (radius N) (radius N^N) n^k := by
      apply sum_le_sum
      intro n hn
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      have c : (n:ℝ) ≤ (N:ℝ)+a := by exact_mod_cast hi
      have e := abs_le.mp (peak_close N n hN δ (by linarith) lo)
      have s : 1-(δ/12)^2 ≤ bump (radius N) (radius N^N) n := by
        unfold bump
        nlinarith [mul_nonneg (sub_nonneg.mpr e.2) (show 0≤δ/12+(radius N^N-radius N^n)
          by linarith)]
      exact mul_le_mul (term_mass N n hN lo (by omega)) (pow_le_pow_left l s k)
        (pow_nonneg l k) (by unfold scale; positivity)
    _ ≤ W := by
      apply sum_le_hasSum _ _ hp
      intro n _
      have bb := (bump_bounds _ _ n r.le u.le (pow_nonneg r.le N) (pow_le_one N r.le u.le)).1
      unfold scale
      positivity

#print axioms unit_mass
#print axioms term_mass
#print axioms massBounds
#print axioms peak_mass
end
end Boundary214
