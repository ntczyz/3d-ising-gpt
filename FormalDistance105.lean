import AlgebraicDistance105
import Cauchy105
namespace FormalDistance105
open Filter BigOperators AlgebraicDistance105
noncomputable section

def mon (i n : ℕ) : ℝ := if n=i then 1 else 0
def conv (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ p∈Finset.antidiagonal n,a p.1*b p.2
def cpower (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => mon 0
  | j+1 => conv (cpower a j) a
def cpoly (P : Bivar) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ p∈mons P,coeff P p*conv (mon p.1) (cpower a p.2) n

def Rep (a : ℕ → ℝ) (x v : ℝ) :=
  (∀ n,0≤a n) ∧ HasSum (fun n => a n*x^n) v

theorem mon_rep (i : ℕ) (x : ℝ) : Rep (mon i) x (x^i) := by
  refine ⟨fun n => by simp [mon]; split_ifs <;> norm_num,?_⟩
  convert hasSum_ite_eq i (x^i) using 1
  funext n; by_cases h : n=i <;> simp [mon,h]

theorem conv_rep {a b : ℕ → ℝ} {x u v : ℝ} (hx : 0≤x) (ha : Rep a x u) (hb : Rep b x v) :
    Rep (conv a b) x (u*v) := by
  have norms (c : ℕ → ℝ) (w : ℝ) (hc : Rep c x w) : Summable (fun n => ‖c n*x^n‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hc.1 _) (pow_nonneg hx _))] using hc.2.summable
  have s := summable_norm_sum_mul_antidiagonal_of_summable_norm (norms _ _ ha) (norms _ _ hb)
  have tt := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (norms _ _ ha) (norms _ _ hb)
  rw [ha.2.tsum_eq,hb.2.tsum_eq] at tt
  have term (n : ℕ) : conv a b n*x^n =
      ∑ p∈Finset.antidiagonal n,(a p.1*x^p.1)*(b p.2*x^p.2) := by
    rw [conv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [←Finset.mem_antidiagonal.mp hp,pow_add]; ring
  refine ⟨fun n => Finset.sum_nonneg (fun i _ => mul_nonneg (ha.1 _) (hb.1 _)),?_⟩
  simp_rw [term]
  exact tt ▸ s.of_norm.hasSum

theorem power_rep {a : ℕ → ℝ} {x u : ℝ} (hx : 0≤x) (ha : Rep a x u) (j : ℕ) :
    Rep (cpower a j) x (u^j) := by
  induction j with
  | zero => simpa [cpower] using mon_rep 0 x
  | succ j ih => simpa [cpower,pow_succ] using conv_rep hx ih ha

theorem evaluate (P : Bivar) {a : ℕ → ℝ} {x v : ℝ} (hx : 0≤x) (ha : Rep a x v) :
    HasSum (fun n => cpoly P a n*x^n) (eval P x v) := by
  rw [expanded]
  simp only [cpoly,Finset.sum_mul,mul_assoc]
  apply hasSum_sum
  intro p _
  exact (conv_rep hx (mon_rep p.1 x) (power_rep hx ha p.2)).2.mul_left _

theorem rep_inside (a : ℕ → ℝ) (ρ A : ℝ) (hρ : 0<ρ) (non : ∀ n,0≤a n)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*a n)) atTop (nhds A)) (x : ℝ) (hx : 0<x) (hr : x<ρ) :
    Rep a x (Radial105.value a x) := by
  have ev := (amp.eventually (gt_mem_nhds (show A<A+1 by linarith))).and (eventually_ge_atTop 1)
  obtain ⟨M,hm⟩ := eventually_atTop.mp ev
  let b := fun n => ρ^n*a n
  let cap := |A|+1+∑ i∈Finset.range M,b i
  have b0 (n) : 0≤b n := mul_nonneg (pow_nonneg hρ.le _) (non _)
  have ge (n) : b n≤cap := by
    by_cases h : n<M
    · have z := Finset.single_le_sum (s:=Finset.range M) (f:=b) (fun i _ => b0 i) (Finset.mem_range.mpr h)
      dsimp [cap]; linarith [abs_nonneg A]
    · obtain ⟨hh,hn⟩ := hm n (by omega)
      change (n:ℝ)*b n<A+1 at hh
      have one : (1:ℝ)≤n := by exact_mod_cast hn
      dsimp only [cap]; nlinarith only [hh,mul_nonneg (sub_nonneg.mpr one) (b0 n),le_abs_self A,
        Finset.sum_nonneg (s:=Finset.range M) (fun i _ => b0 i)]
  have geo := (summable_geometric_of_lt_one (div_nonneg hx.le hρ.le) ((div_lt_one hρ).2 hr)).mul_left cap
  refine ⟨non,(Summable.of_nonneg_of_le (fun n => mul_nonneg (non n) (pow_nonneg hx.le n)) (fun n => ?_) geo).hasSum⟩
  have eq : a n*x^n=b n*(x/ρ)^n := by dsimp only [b]; rw [div_pow]; field_simp; ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (ge n) (pow_nonneg (div_nonneg hx.le hρ.le) _)

theorem transcendental (a : ℕ → ℝ) (ρ A : ℝ) (hρ : 0<ρ) (hA : 0<A) (non : ∀ n,0≤a n)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*a n)) atTop (nhds A)) :
    ∀ P : Bivar,P≠0 → ¬∀ n,cpoly P a n=0 := by
  intro P hP h
  apply AlgebraicDistance105.transcendental a ρ A hρ hA non amp P hP
  intro x hx hr
  have z := evaluate P hx.le (rep_inside a ρ A hρ non amp x hx hr)
  simp only [h,zero_mul] at z
  exact z.unique hasSum_zero

end
end FormalDistance105
#print axioms FormalDistance105.transcendental

