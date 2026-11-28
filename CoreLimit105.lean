import Tannery105
import Cauchy105
import Return100
import RealGram104

namespace CoreLimit105
open BigOperators Filter
noncomputable section

def coeff (N k : ℕ) (u : ℝ) := (N.choose k:ℝ)*u^k

theorem coeff_cap (N k : ℕ) (u : ℝ) (hu : 0≤u) :
    coeff N k u ≤ ((N:ℝ)*u)^k/k.factorial := by
  apply (le_div_iff (by exact_mod_cast Nat.factorial_pos k)).2
  have h := Nat.descFactorial_le_pow N k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have cast : (k.factorial:ℝ)*(N.choose k:ℝ)≤(N:ℝ)^k := by exact_mod_cast h
  unfold coeff
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right cast (pow_nonneg hu k)]

theorem coeff_limit {A : Type*} (l : Filter A) (N : A → ℕ) (u : A → ℝ) (s : ℝ)
    (hN : Tendsto N l atTop) (hu : Tendsto u l (nhds 0))
    (hNu : Tendsto (fun z => (N z:ℝ)*u z) l (nhds s)) (k : ℕ) :
    Tendsto (fun z => coeff (N z) k (u z)) l (nhds (s^k/k.factorial)) := by
  induction k with
  | zero => simpa [coeff] using (tendsto_const_nhds : Tendsto (fun _ : A => (1:ℝ)) l (nhds 1))
  | succ k ih =>
    have h1 := (ih.mul (hNu.sub (hu.const_mul (k:ℝ)))).div_const ((k:ℝ)+1)
    apply Tendsto.congr' _ (by simpa only [mul_zero,sub_zero,pow_succ,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,div_div,mul_comm (k.factorial:ℝ)] using h1)
    filter_upwards [hN.eventually_ge_atTop k] with z hz
    have eq := Nat.choose_succ_right_eq (N z) k
    have cast : ((N z).choose (k+1):ℝ)*((k:ℝ)+1)=( (N z).choose k:ℝ)*((N z:ℝ)-k) := by
      have e := congrArg (fun n : ℕ => (n:ℝ)) eq
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hz] using e
    dsimp only [coeff]
    apply (div_eq_iff (by positivity : (k:ℝ)+1≠0)).2
    rw [pow_succ]
    linear_combination -(u z ^ k*u z)*cast

theorem count_le (k : ℕ) : (Return100.returning k).card≤4^k := by
  unfold Return100.returning
  apply le_trans (Finset.card_filter_le _ _)
  simp [Finset.card_product,←mul_pow]

def core (N : ℕ) (u : ℝ) := ∑' k : ℕ, coeff N k u*(Return100.returning k).card
def target (s : ℝ) := ∑' k : ℕ, (s^k/k.factorial)*(Return100.returning k).card

theorem core_limit {A : Type*} (l : Filter A) (N : A → ℕ) (u : A → ℝ) (s S : ℝ)
    (hN : Tendsto N l atTop) (hu : Tendsto u l (nhds 0))
    (hNu : Tendsto (fun z => (N z:ℝ)*u z) l (nhds s))
    (bounds : ∀ᶠ z in l, 0≤u z ∧ (N z:ℝ)*u z≤S) :
    Tendsto (fun z => core (N z) (u z)) l (nhds (target s)) := by
  apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (S*4))
  · intro k
    exact (coeff_limit l N u s hN hu hNu k).mul_const _
  · filter_upwards [bounds] with z h
    intro k
    have c := coeff_cap (N z) k (u z) h.1
    have p : 0≤coeff (N z) k (u z) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.1 _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p (Nat.cast_nonneg _)),mul_pow]
    have co : ((Return100.returning k).card:ℝ) ≤ 4^k := by exact_mod_cast count_le k
    have c' := c.trans (div_le_div_of_nonneg_right (pow_le_pow_left (mul_nonneg (Nat.cast_nonneg _) h.1) h.2 k) (Nat.cast_nonneg _))
    have all := mul_le_mul c' co (Nat.cast_nonneg _) (p.trans c')
    simpa only [div_mul_eq_mul_div] using all

theorem identify (s : ℝ) : target s=RealGram104.value s := by
  let f (k : ℕ) := s^k/(k.factorial:ℝ)*(Return100.returning k).card
  let g (k : ℕ) := (CutBessel104.atom s k)^2
  have odd (k : ℕ) : f (2*k+1)=0 := by
    have h : Return100.returning (2*k+1)=∅ := by
      ext a
      simp only [Return100.returning,Finset.mem_filter,Finset.not_mem_empty,iff_false,not_and]
      intro _ e
      have t := (Return100.closed_iff _ _).mp e
      omega
    simp [f,h]
  have even (n : ℕ) : f (2*n)=∑ ij ∈ Finset.antidiagonal n,g ij.1*g ij.2 := by
    have id' : ((Return100.returning (2*n)).card:ℝ)/((2*n).factorial:ℝ) =
      ∑ ij ∈ Finset.antidiagonal n,1/(ij.1.factorial:ℝ)^2*(1/(ij.2.factorial:ℝ)^2) := by
      have h := congrArg (Rat.castHom ℝ) (Return100.bessel_square n)
      simpa only [map_sum,map_div₀,map_mul,map_one,map_pow,map_natCast] using h
    change s^(2*n)/_*_=_
    calc
      _ = s^(2*n)*(((Return100.returning (2*n)).card:ℝ)/((2*n).factorial:ℝ)) := by ring
      _ = _ := by
        rw [id',Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ij hij
        have hm := Finset.mem_antidiagonal.mp hij
        rw [←hm,mul_add,pow_add]
        simp only [g,CutBessel104.atom,div_pow,Nat.mul_comm 2 _,pow_mul]
        ring
  have normg : Summable (fun k => ‖g k‖) := by
    simpa [g,Real.norm_eq_abs] using RealGram104.atoms s
  have termsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm normg normg).of_norm
  have es : Summable (fun k => f (2*k)) := by simpa only [even] using termsum
  have os : Summable (fun k => f (2*k+1)) := by simp only [odd]; exact summable_zero
  change (∑' n, f n)=(∑' n,g n)^2
  rw [←tsum_even_add_odd es os,pow_two,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm normg normg]
  simp only [even,odd,tsum_zero,add_zero]

end
end CoreLimit105
