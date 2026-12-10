import TraceThree136
import Mathlib.NumberTheory.Padics.PadicVal
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic

namespace TraceDigits136

def ones (n : ℕ) := (Nat.digits 2 n).sum

@[simp] theorem ones_zero : ones 0=0 := rfl

theorem ones_even (a : ℕ) : ones (2*a)=ones a := by
  rcases eq_or_ne a 0 with rfl | h
  · rfl
  · have hh := Nat.digits_add 2 (by decide) 0 a (by decide) (Or.inr h)
    simpa [ones] using congrArg List.sum hh

theorem ones_odd (a : ℕ) : ones (2*a+1)=ones a+1 := by
  have hh := Nat.digits_add 2 (by decide) 1 a (by decide) (Or.inl (by decide))
  simpa [ones,Nat.add_comm] using congrArg List.sum hh

theorem ones_pos (n : ℕ) (hn : 0<n) : 0<ones n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases even : n%2=0
    · have nd : n=2*(n/2) := by omega
      have hhalf := ih (n/2) (by omega) (by omega)
      exact (show ones n=ones (n/2) from (congrArg ones nd).trans (ones_even _)).symm ▸ hhalf
    · rw [show n=2*(n/2)+1 by omega,ones_odd]
      omega

theorem ones_pow (k : ℕ) : ones (2^k)=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ',ones_even,ih]

theorem ones_one (n : ℕ) : ones n=1 ↔ ∃ k : ℕ, n=2^k := by
  constructor
  · intro hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have pos : 0<n := by
        by_contra h
        have e : n=0 := by omega
        simp [e] at hn
      by_cases even : n%2=0
      · have nd : n=2*(n/2) := by omega
        have hn' : ones (n/2)=1 := ((congrArg ones nd).trans (ones_even _)).symm.trans hn
        obtain ⟨k,hk⟩ := ih (n/2) (by omega) hn'
        exact ⟨k+1,by rw [pow_succ',←hk]; omega⟩
      · have nd : n=2*(n/2)+1 := by omega
        have hz : ones (n/2)=0 := by
          rw [nd,ones_odd] at hn
          omega
        have e : n/2=0 := by
          by_contra h
          have hpos := ones_pos (n/2) (by omega)
          omega
        exact ⟨0,by norm_num; omega⟩
  · rintro ⟨k,rfl⟩
    exact ones_pow k

theorem ones_mersenne (k : ℕ) : ones (2^k-1)=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : 0<(2:ℕ)^k := pow_pos (by decide) _
    rw [pow_succ',show 2*2^k-1=2*(2^k-1)+1 by omega,ones_odd,ih]

theorem val_odd (a : ℕ) : padicValNat 2 (2*a+1)=0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

theorem carry (n : ℕ) : ones (n+1)+padicValNat 2 (n+1)=ones n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases even : n%2=0
    · rw [show n=2*(n/2) by omega,ones_even,ones_odd,val_odd,add_zero]
    · let a := n/2
      have nd : n=2*a+1 := by dsimp [a]; omega
      have prev := ih a (by dsimp [a]; omega)
      rw [nd,ones_odd,show 2*a+1+1=2*(a+1) by omega,ones_even,
        padicValNat.mul (by decide) (by omega),padicValNat.self (by decide)]
      omega

theorem central_val (n : ℕ) : padicValNat 2 n.centralBinom=ones n := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p:=2) (k:=n) (n:=n)
  change (2-1)*padicValNat 2 ((n+n).choose n)=ones n + ones n - ones (n+n) at h
  rw [←two_mul,ones_even] at h
  simpa [Nat.centralBinom] using h

def integerMoment (j : ℕ) : ℤ :=
  let a : ℤ := (2*j).choose j
  let b : ℤ := (2*j).choose (j+1)
  let c : ℤ := (2*j).choose (j+2)
  a^3+2*b^2*c-a*c^2-2*a*b^2

def M (j : ℕ) : ℕ := (integerMoment j).toNat

theorem integer_cast (j : ℕ) : (integerMoment j : ℚ)=TraceThree136.moment j := by
  simp [integerMoment,TraceThree136.moment,TraceThree136.toeplitz,Matrix.det_fin_three]
  ring

theorem cast_M (j : ℕ) : (M j : ℚ)=TraceThree136.moment j := by
  have h := Nat.centralBinom_pos j
  have pos : 0≤TraceThree136.moment j := by rw [TraceThree136.moment_formula]; positivity
  rw [←integer_cast] at pos ⊢
  have hz : 0≤integerMoment j := by exact_mod_cast pos
  exact_mod_cast Int.toNat_of_nonneg hz

theorem cleared (j : ℕ) : M j*((j+1)^3*(j+2)^2)=4*(2*j+1)^2*j.centralBinom^3 := by
  have h := (cast_M j).trans (TraceThree136.moment_formula j)
  have hh := (eq_div_iff (by positivity)).1 h
  exact_mod_cast hh

theorem M_pos (j : ℕ) : 0<M j := by
  have hb := Nat.centralBinom_pos j
  have h := cleared j
  by_contra hn
  rw [show M j=0 by omega,zero_mul] at h
  have positive : 0<4*(2*j+1)^2*j.centralBinom^3 := by positivity
  omega

theorem valuation (j : ℕ) :
    padicValNat 2 (M j)+3=ones (j+1)+2*ones (j+2) := by
  have h := congrArg (padicValNat 2) (cleared j)
  have hb := Nat.centralBinom_pos j
  have hm := M_pos j
  have four : padicValNat 2 4=2 := by
    exact padicValNat.prime_pow 2
  simp (disch := positivity) only [padicValNat.mul,
    padicValNat.pow,central_val,four,val_odd] at h
  have p := carry j
  have q := carry (j+1)
  change ones (j+2)+padicValNat 2 (j+2)=ones (j+1)+1 at q
  omega

#print axioms valuation

theorem odd_val (a : ℕ) : padicValNat 2 (M (2*a+1))+1=3*ones (a+1) := by
  have h := valuation (2*a+1)
  rw [show 2*a+1+1=2*(a+1) by omega,show 2*a+1+2=2*(a+1)+1 by omega,
    ones_even,ones_odd] at h
  omega

theorem even_val (a : ℕ) : padicValNat 2 (M (2*a))+2=ones a+2*ones (a+1) := by
  have h := valuation (2*a)
  rw [show 2*a+2=2*(a+1) by omega,ones_odd,ones_even] at h
  omega

theorem mod_eight_odd (a : ℕ) :
    M (2*a+1)%8 = if ones (a+1)=1 then 4 else 0 := by
  have h := odd_val a
  have hp := (M_pos (2*a+1)).ne'
  by_cases h1 : ones (a+1)=1
  · rw [if_pos h1]
    have hd : 4 ∣ M (2*a+1) := (padicValNat_dvd_iff_le hp (p:=2) (n:=2)).2 (by omega)
    have hn : ¬8 ∣ M (2*a+1) := fun h8 => by
      have high := (padicValNat_dvd_iff_le hp (p:=2) (n:=3)).1 h8
      omega
    omega
  · rw [if_neg h1]
    exact Nat.mod_eq_zero_of_dvd ((padicValNat_dvd_iff_le hp (p:=2) (n:=3)).2 (by omega))

theorem mod_eight_even (a : ℕ) : M (2*a)%8 =
    if a=0 then 1 else if a=1 then 2 else if a=3 then 4 else 0 := by
  by_cases h0 : a=0
  · subst a; decide
  by_cases h1 : a=1
  · subst a; decide
  by_cases h3 : a=3
  · subst a; decide
  simp only [if_neg h0,if_neg h1,if_neg h3]
  apply Nat.mod_eq_zero_of_dvd
  apply (padicValNat_dvd_iff_le (M_pos (2*a)).ne' (p:=2) (n:=3)).2
  have h := even_val a
  have pos1 := ones_pos a (by omega)
  have pos2 := ones_pos (a+1) (by omega)
  by_cases one : ones (a+1)=1
  · obtain ⟨k,hk⟩ := (ones_one _).1 one
    have eq : a=2^k-1 := by omega
    have hk3 : 3≤k := by
      by_contra low
      have cases : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases cases with rfl | rfl | rfl <;> norm_num at hk <;> omega
    have hm : ones a=k := eq ▸ ones_mersenne k
    omega
  · omega

def powerTerm (j : ℕ) := if j=0 then 0 else if ones (j+1)=1 then 4 else 0

theorem support_powerTerm (j : ℕ) : powerTerm j=4 ↔ ∃ k : ℕ, j+1=2^(k+1) := by
  by_cases zero : j=0
  · subst j
    simp only [powerTerm,if_pos rfl,Nat.zero_add]
    constructor
    · intro impossible
      norm_num at impossible
    · rintro ⟨k,h⟩
      rw [pow_succ'] at h
      omega
  · simp only [powerTerm,if_neg zero]
    constructor
    · intro hv
      have ho : ones (j+1)=1 := by
        by_contra hn
        simp [hn] at hv
      obtain ⟨k,hk⟩ := (ones_one _).1 ho
      cases k with
      | zero => simp at hk; omega
      | succ k => exact ⟨k,hk⟩
    · rintro ⟨k,hk⟩
      rw [hk,ones_pow,if_pos rfl]

theorem mod_eight (j : ℕ) : M j%8 = (if j=0 then 1 else 0) +
    (if j=2 then 2 else 0) + (if j=6 then 4 else 0) + powerTerm j := by
  by_cases even : j%2=0
  · obtain ⟨a,rfl⟩ : ∃ a, j=2*a := ⟨j/2,by omega⟩
    rw [mod_eight_even]
    by_cases h0 : a=0
    · subst a; decide
    have hpos := ones_pos a (by omega : 0<a)
    have hp : powerTerm (2*a)=0 := by
      simp [powerTerm,ones_odd,show 2*a≠0 by omega,show ones a+1≠1 by omega]
    rw [hp]
    split_ifs <;> omega
  · obtain ⟨a,rfl⟩ : ∃ a, j=2*a+1 := ⟨j/2,by omega⟩
    rw [mod_eight_odd]
    simp only [powerTerm,if_neg (show 2*a+1≠0 by omega),if_neg (show 2*a+1≠2 by omega),
      if_neg (show 2*a+1≠6 by omega),show 2*a+1+1=2*(a+1) by omega,ones_even,zero_add]
    simp

theorem mod_four (j : ℕ) : M j%4 = (if j=0 then 1 else 0)+(if j=2 then 2 else 0) := by
  have h := mod_eight j
  unfold powerTerm at h
  split_ifs at * <;> omega

theorem large_four (j : ℕ) (hj : 6<j) :
    M j%8=4 ↔ ∃ k : ℕ, j+1=2^(k+1) := by
  rw [mod_eight]
  simp only [if_neg (show j≠0 by omega),if_neg (show j≠2 by omega),
    if_neg (show j≠6 by omega),zero_add]
  exact support_powerTerm j

/-- Every positive proposed period fails after every proposed start index. -/
theorem not_eventually_periodic (N p : ℕ) (hp : 0<p) :
    ∃ j ≥ N, M (j+p)%8 ≠ M j%8 := by
  have grows (n : ℕ) : n<2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ']; omega
  let k := N+p+8
  have big := grows (k+1)
  let j := 2^(k+1)-1
  have hj : j+1=2^(k+1) := by dsimp [j]; omega
  have l : 6<j := by omega
  have four := (large_four j l).2 ⟨k,hj⟩
  refine ⟨j, by omega, ?_⟩
  intro equal
  obtain ⟨e,he⟩ := (large_four (j+p) (by omega)).1 (equal.trans four)
  have hi : k+1<e+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 (by omega)
  have lo : e+1<k+1+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 (by
    rw [pow_succ']; omega)
  omega

#print axioms mod_eight
#print axioms support_powerTerm
#print axioms mod_four
#print axioms not_eventually_periodic

open PowerSeries
noncomputable def series (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk (fun j => (M j : R))

theorem series_over_rationals :
    series ℚ = PowerSeries.mk TraceThree136.moment := by
  ext j
  simpa only [series,coeff_mk] using cast_M j

theorem reduced_four : series (ZMod 4) =
    1 + C (ZMod 4) 2 * X^2 := by
  ext j
  simp only [series,coeff_mk,map_add,coeff_C_mul_X_pow,coeff_one]
  have h := congrArg (fun n : ℕ => (n : ZMod 4)) (mod_four j)
  simpa only [ZMod.natCast_mod,Nat.cast_add,apply_ite,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat] using h

theorem reduced_eight : series (ZMod 8) =
    1 + C (ZMod 8) 2 * X^2 + C (ZMod 8) 4 * X^6 +
    PowerSeries.mk (fun j => (powerTerm j : ZMod 8)) := by
  ext j
  simp only [series,coeff_mk,map_add,coeff_C_mul_X_pow,coeff_one]
  have h := congrArg (fun n : ℕ => (n : ZMod 8)) (mod_eight j)
  simpa only [ZMod.natCast_mod,Nat.cast_add,apply_ite,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat] using h

#print axioms series_over_rationals
#print axioms reduced_four
#print axioms reduced_eight

theorem isolated_four (N d : ℕ) : ∃ n : ℕ, N<n ∧ M n%8=4 ∧
    ∀ i j : ℕ, i+j=n → 0<i → i≤d → M j%8=0 := by
  let k := N+d+8
  have grows (a : ℕ) : a<2^a := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ']; omega
  have big := grows k
  let n := 2^(k+1)-1
  have hn : n+1=2^(k+1) := by dsimp [n]; rw [pow_succ']; omega
  refine ⟨n,by omega,(large_four n (by omega)).2 ⟨k,hn⟩,?_⟩
  intro i j hij hi hd
  have off : ¬∃ e : ℕ,j+1=2^(e+1) := by
    rintro ⟨e,he⟩
    have left : k<e+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 (by omega)
    have right : e+1<k+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 (by omega)
    omega
  have nonfour := mt (support_powerTerm j).1 off
  rw [mod_eight]
  simp only [if_neg (show j≠0 by omega),if_neg (show j≠2 by omega),
    if_neg (show j≠6 by omega),zero_add]
  unfold powerTerm at *
  split_ifs at * <;> omega

/-- In the finite ring, rationality is interpreted with a unit constant denominator. -/
theorem no_regular_quotient (P Q : Polynomial (ZMod 8)) (unit : IsUnit (Q.coeff 0)) :
    (Q : PowerSeries (ZMod 8))*series (ZMod 8) ≠ (P : PowerSeries (ZMod 8)) := by
  obtain ⟨n,hp,h4,hgap⟩ := isolated_four P.natDegree Q.natDegree
  intro eqn
  have h := congrArg (coeff (ZMod 8) n) eqn
  rw [coeff_mul,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt hp,
    Finset.sum_eq_single (0,n)] at h
  · simp only [Polynomial.coeff_coe,series,coeff_mk] at h
    rw [←ZMod.natCast_mod (M n) 8,h4] at h
    have zero : (4:ZMod 8)=0 := unit.mul_right_eq_zero.mp h
    exact (by decide : (4:ZMod 8)≠0) zero
  · rintro ⟨i,j⟩ mem ne
    have add : i+j=n := Finset.mem_antidiagonal.mp mem
    have inh : i≠0 := by
      rintro rfl
      have ej : j=n := by omega
      exact ne (by rw [ej])
    simp only [Polynomial.coeff_coe,series,coeff_mk]
    by_cases low : i≤Q.natDegree
    · rw [←ZMod.natCast_mod (M j) 8,hgap i j add (by omega) low]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<i),zero_mul]
  · simp

#print axioms no_regular_quotient
end TraceDigits136
