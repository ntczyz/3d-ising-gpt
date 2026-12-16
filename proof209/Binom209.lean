import Center208

namespace Return209
open Saturate208 TraceDigits136

theorem off_middle {n i : ℕ} (hi : 0<i) (hj : i<2^(n+1)) (hk : i≠2^n) :
    4 ∣ (2^(n+1)).choose i := by
  have small : ¬ 2^n ∣ i := by
    rintro ⟨t,ht⟩
    rw [pow_succ,ht] at hj
    have lt : t < 2 := lt_of_mul_lt_mul_left hj (Nat.zero_le _)
    rcases (show t=0 ∨ t=1 by omega) with e|e <;> rw [e] at ht <;> simp at ht <;> omega
  have low : ¬ n ≤ padicValNat 2 i :=
    fun h => small ((padicValNat_dvd_iff_le hi.ne').2 h)
  have hi' : 2^(n+1) ∣ (2^(n+1)).choose i*i := by
    have f (m k : ℕ) (h1 : 0<m) (h2 : 0<k) : m ∣ m.choose k*k := by
      cases m with
      | zero => omega
      | succ m =>
        cases k with
        | zero => omega
        | succ k => exact ⟨m.choose k,(Nat.succ_mul_choose_eq m k).symm⟩
    exact f _ _ (by positivity) hi
  have nc := (Nat.choose_pos hj.le).ne'
  have h := (padicValNat_dvd_iff_le (mul_ne_zero nc hi.ne')).1 hi'
  rw [padicValNat.mul nc hi.ne'] at h
  exact (padicValNat_dvd_iff_le nc (p:=2) (n:=2)).2 (by omega)

theorem dyadic_row (k i : ℕ) (hi : i ≤ 2^(k+1)) :
    (Nat.choose (2^(k+1)) i)^2 % 8 =
      if i=0 ∨ i=2^(k+1) then 1 else if i=2^k then 4 else 0 := by
  split
  · rename_i h
    rcases h with rfl|rfl <;> simp
  rename_i h
  split
  · rename_i h'
    subst i
    have hm := (Center.first_bit (2^k) (by positivity)).2 ⟨k,rfl⟩
    rw [pow_succ' 2 k]
    change (Nat.centralBinom (2^k))^2 % 8 = 4
    omega
  rename_i h'
  obtain ⟨a,ha⟩ := off_middle (i:=i) (n:=k) (by omega) (by omega) h'
  rw [ha,show (4*a)^2=8*(2*a^2) by ring]
  omega

#print axioms off_middle
#print axioms dyadic_row
end Return209
