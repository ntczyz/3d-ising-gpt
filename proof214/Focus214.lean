import Leak214
import Osc214
namespace Boundary214
open Filter
noncomputable section

def increments (B : ℕ → ℝ) := ∀ m d : ℕ, ∀ t : ℝ, 0<t →
  |↑(m+d)*B (m+d)-↑m*B m| ≤ t*(m*B m)+(1+1/t)*(d*B d)

theorem localOrFar (B : ℕ → ℝ) (N : ℕ) (t : ℝ) (hN : 1≤N)
    (ht : 0<t) (tu : t ≤1) (h : ∀ n,0≤B n ∧ B n≤3) (g : increments B) (n : ℕ) :
    |B n - B N| ≤ 12*t ∨ bump (radius N) (radius N^N) n ≤ 1-(t^2/6)^2 := by
  rcases le_total |(n:ℝ)-N| (t^2*N) with a|a
  · exact Or.inl (localMod N n (B N) (B n) t (by exact_mod_cast hN) ht tu (h n) a
      (two_sided B h g n N t ht))
  · right
    have z := peak_far N n hN (t^2) (by positivity) (by nlinarith) a
    have l := pow_le_pow_left (by positivity : 0 ≤ t^2/6) z 2
    rw [sq_abs] at l
    unfold bump
    nlinarith

theorem focus (B : ℕ → ℝ) (M : ℝ → ℝ) (N k : ℕ) (t m D : ℝ) (hN : 1≤N)
    (ht : 0<t) (tu : t ≤1) (h : ∀ n,0≤B n ∧ B n≤3) (g : increments B)
    (a : ∀ r,0<r → r<1 → HasSum (fun n => scale r n*B n) (M r))
    (cap : ∀ i ≤ 2*k, |M (radius N^(i+1))-m| ≤ D) :
    |B N-m| ≤ 12*t+(3*(1-(t^2/6)^2)^k+3^k*D)/(t^2/96*(1-(t^2/12)^2)^k) := by
  obtain ⟨r,u,_⟩ := radius_bounds N hN
  have c := pow_nonneg r.le N
  have b := pow_le_one N r.le u.le
  obtain ⟨W,sw,_⟩ := massBounds k _ _ r u c b
  obtain ⟨P,sp,p⟩ := lowpass B M _ m D _ k r u c b a cap
  have ts : t^2 ≤ 1 := by nlinarith
  have lo := peak_mass N k (t^2) W hN (by positivity) ts sw
  have x : 0 < 1-(t^2/12)^2 := by nlinarith [sq_nonneg t]
  have y : 0 ≤ 1-(t^2/6)^2 := by nlinarith [sq_nonneg t]
  have gap0 : 0 < t^2/96*(1-(t^2/12)^2)^k := by positivity
  have w := leak B m W P (12*t) _ k _ _ (unit_mass _ r u) sw sp N
    (localOrFar B N t hN ht tu h g) h
    (fun n => ⟨by unfold scale; positivity,(bump_bounds _ _ n r.le u.le c b).1⟩)
    (by positivity) y
  apply (approximate _ _ _ _ _ _ _ (lt_of_lt_of_le gap0 lo) w p).trans
  have d : 0 ≤ D := (abs_nonneg _).trans (cap 0 (by omega))
  exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) gap0 lo) _

theorem testchoice (ε : ℝ) (h : 0 < ε) : ∃ (t D : ℝ) (k : ℕ), 0<t ∧ t≤1 ∧ 0<D ∧
    12*t+(3*(1-(t^2/6)^2)^k+3^k*D)/(t^2/96*(1-(t^2/12)^2)^k)<ε := by
  let t : ℝ := min 1 (ε/48)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have a : t ≤ 1 := min_le_left _ _
  have b : t ≤ ε/48 := min_le_right _ _
  let u := 1-(t^2/12)^2
  let v := 1-(t^2/6)^2
  have sq : t^2 ≤ 1 := by nlinarith
  have p : 0 < u := by dsimp [u]; nlinarith [sq_nonneg t]
  have q : 0 ≤ v := by dsimp [v]; nlinarith [sq_nonneg t]
  have s : v < u := by dsimp [u,v]; nlinarith [show 0 < (t^2)^2 by positivity]
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg q p.le) ((div_lt_one p).mpr s)
  obtain ⟨k,hk⟩ := (z.eventually (gt_mem_nhds
    (show 0 < ε/9*(t^2/96) by positivity))).exists
  change (v/u)^k < _ at hk
  rw [div_pow,div_lt_iff (by positivity)] at hk
  let w := t^2/96*u^k
  have wp : 0 < w := by dsimp [w]; positivity
  let D := (ε/3*w)/3^k
  have e : 3^k*D=ε/3*w := mul_div_cancel₀ _ (by positivity)
  refine ⟨t,D,k,ht,a,by dsimp [D]; positivity,?_⟩
  change 12*t+(3*v^k+3^k*D)/w < ε
  have j : (3*v^k+3^k*D)/w < 2*ε/3 := by
    rw [e,div_lt_iff wp]
    dsimp [w]
    linarith only [hk]
  linarith

theorem finite_eps {Y : Type*} (g : ℕ → ℕ → Y → ℝ) (d : ℝ)
    (h : ∀ i, ∀ᶠ n in atTop, ∀ x, g i n x ≤ d) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ i ≤ k, ∀ x, g i n x ≤ d := by
  induction k with
  | zero =>
    filter_upwards [h 0] with n hn i hi
    rwa [show i=0 by omega]
  | succ k ih =>
    filter_upwards [ih,h (k+1)] with n hn h1 i hi
    by_cases a : i=k+1
    · rwa [a]
    exact hn i (by omega)

theorem transferUniform {X : Type*} (B : X → ℕ → ℝ) (M : X → ℝ → ℝ) (m : X → ℝ)
    (b : ∀ x n, 0≤B x n ∧ B x n≤3) (g : ∀ x,increments (B x))
    (a : ∀ x r,0<r → r<1 → HasSum (fun n => scale r n*B x n) (M x r))
    (e : ∀ j : ℕ, ∀ d : ℝ, 0<d → ∀ᶠ N in atTop, ∀ x, |M x (radius N^(j+1))-m x|≤d)
    (ε : ℝ) (hε : 0<ε) : ∀ᶠ N in atTop, ∀ x, |B x N-m x| < ε := by
  obtain ⟨t,D,k,ht,tu,dp,bound⟩ := testchoice ε hε
  have cap := finite_eps (fun j N x => |M x (radius N^(j+1))-m x|) D
    (fun j => e j D dp) (2*k)
  filter_upwards [cap,eventually_ge_atTop 1] with N hn hN x
  exact lt_of_le_of_lt (focus (B x) (M x) N k t (m x) D hN ht tu (b x) (g x) (a x)
    (fun j hj => hn j hj x)) bound

#print axioms localOrFar
#print axioms focus
#print axioms testchoice
#print axioms finite_eps
#print axioms transferUniform
end
end Boundary214
