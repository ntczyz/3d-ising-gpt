import Newton190

/-! Radius-one ball centred on a cubic-lattice bond.
u₀=0, uₙ₊₁=[zⁿ] (1-z)(1+z³)/(1+4z²+6z³+4z⁵+z⁶). -/
namespace Fan190
open Newton190

def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => -4
  | 4 => -1
  | 5 => 21
  | n+6 => -4*u (n+4)-6*u (n+3)-4*u (n+1)-u n

theorem recur (n : ℕ) :
    u (n+6)+4*u (n+4)+6*u (n+3)+4*u (n+1)+u n=0 := by
  rw [show u (n+6)= -4*u (n+4)-6*u (n+3)-4*u (n+1)-u n by rfl]
  ring

theorem odd_index (m : ℕ) (h : m%3≠0) : u m % 2=1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => contradiction
    | 1 => decide
    | 2 => decide
    | 3 => omega
    | 4 => decide
    | 5 => decide
    | n+6 =>
      have p := ih n (by omega) (by omega)
      have q := recur n
      omega

set_option maxHeartbeats 1200000 in
theorem stride (n : ℕ) :
    u (n+18)+18*u (n+15)+175*u (n+12)+444*u (n+9)+303*u (n+6)+
       82*u (n+3)+u n=0 := by
  linear_combination (recur (n+12))-4*(recur (n+10))+12*(recur (n+9))+
    16*(recur (n+8))-28*(recur (n+7))+38*(recur (n+6))+32*(recur (n+5))-
    28*(recur (n+4))+12*(recur (n+3))+16*(recur (n+2))-4*(recur (n+1))+(recur n)

def f (m : ℕ) := (-1:ℤ)^m * u (3*m)
theorem shift (m i : ℕ) : f (m+i)=(-1:ℤ)^m*(-1:ℤ)^i*u (3*m+3*i) := by
  rw [f,pow_add,mul_add]

def law (b : ℕ → ℤ) :=
  b 6=12*b 5-100*b 4-96*b 3+144*b 2+192*b 1+64*b 0

set_option maxHeartbeats 1500000 in
theorem init (m : ℕ) : law (fun j => delta f j m) := by
  have a : f (m+6)-18*f (m+5)+175*f (m+4)-444*f (m+3)+303*f (m+2)-
      82*f (m+1)+f m=0 := by
    rw [shift,shift,shift,shift,shift,shift,f]
    norm_num
    linear_combination (-1:ℤ)^m*(stride (3*m))
  unfold law
  simp only [delta]
  linear_combination a

theorem all (k m : ℕ) : law (fun j => delta f (k+j) m) := by
  induction k generalizing m with
  | zero => simpa only [zero_add] using init m
  | succ k ih =>
    have a := ih (m+1)
    have b := ih m
    unfold law at *
    have d (j : ℕ) : delta f (k.succ+j) m=delta f (k+j) (m+1)-delta f (k+j) m := by
      rw [Nat.succ_add]; rfl
    simp only [d]
    linear_combination a-b

set_option maxHeartbeats 1500000 in
theorem powers (k : ℕ) : (2:ℤ)^(k+1)∣delta f k 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | m+6 =>
      obtain ⟨a,ha⟩ := ih m (by omega)
      obtain ⟨b,hb⟩ := ih (m+1) (by omega)
      obtain ⟨c,hc⟩ := ih (m+2) (by omega)
      obtain ⟨d,hd⟩ := ih (m+3) (by omega)
      obtain ⟨e,he⟩ := ih (m+4) (by omega)
      obtain ⟨g,hg⟩ := ih (m+5) (by omega)
      refine ⟨6*g-25*e-12*d+9*c+6*b+a,?_⟩
      have h := all m 0
      simp only [law,add_zero] at h
      rw [h,ha,hb,hc,hd,he,hg]
      ring

theorem precise (k b : ℕ) : ∃ w : ℤ, f (2^k*(2*b+1))=2^(k+2)*(2*w+1) :=
  Newton190.leading (by decide) (by decide) (by decide) powers rfl

theorem never (m : ℕ) (h : 0<m) : u m≠0 := by
  by_cases e : m%3=0
  · have q := Newton190.never_zero (by decide) (by decide) (by decide) powers
        (show 0<m/3 by omega)
    unfold f at q
    rw [show 3*(m/3)=m by omega] at q
    exact fun w => q (by rw [w,mul_zero])
  · have a := odd_index m e
    omega

#print axioms recur
#print axioms odd_index
#print axioms stride
#print axioms init
#print axioms all
#print axioms powers
#print axioms precise
#print axioms never
end Fan190
