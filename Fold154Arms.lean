import Fold154Risk
open Finset
open scoped BigOperators
noncomputable section
namespace Fold154
variable {I W : Type*} [Fintype I] [Fintype W]

/-- For one open-edge sample, select one seed for each marked cluster.
Unused seeds carry score and query count zero. -/
theorem sample (a : ℝ) (k : I → ℕ) (y : I → ℝ) (ok : ∀ i,k i=0 → y i=0)
    (n : ℕ) (many : (∑ i,k i) ≤ 2*n) :
    2*a*(∑ i,y i) ≤ a^2*(2*n)+(∑ i,y i^2/(k i:ℝ)) := by
  have h := sum_le_sum (s:=univ) (fun i _ => young a (y i) (k i) (ok i))
  rw [←mul_sum,sum_add_distrib,←mul_sum] at h
  refine le_trans h (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) _)
  exact_mod_cast many

theorem two_arms (p : ℝ) (lo : 0≤p) (hi : p≤1)
    (n : ℕ) (hn : 0<n) (h : ℝ)
    (w : W → ℝ) (pos : ∀ x,0≤w x) (norm : (∑ x,w x)=1)
    (k : W → I → ℕ) (y : W → I → ℝ) (ok : ∀ x i,k x i=0 → y x i=0)
    (many : ∀ x,(∑ i,k x i) ≤ 2*n)
    (incident : (∑ x,w x*(∑ i,y x i)) = p*h)
    (T : I → Tree) (time : ∀ i,depth (T i) ≤ n)
    (dom : ∀ i,(∑ x,w x*(y x i^2/(k x i:ℝ))) ≤ risk p (T i) 0 0) :
    (p*h)^2 ≤ 2*n*(Fintype.card I:ℝ)*(p*(1-p)*harmonic n) := by
  have avg (a : ℝ) : 2*a*(p*h) ≤ a^2*(2*n)+(Fintype.card I:ℝ)*(p*(1-p)*harmonic n) := by
    have b := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left
      (sample a (k x) (y x) (ok x) n (many x)) (pos x))
    have e (x) : w x*(2*a*(∑ i,y x i))=2*a*(w x*(∑ i,y x i)) := by ring
    simp only [e,←mul_sum,mul_add,sum_add_distrib,←sum_mul,norm,one_mul,incident] at b
    refine le_trans b (add_le_add_left ?_ _)
    simp only [mul_sum]
    rw [sum_comm]
    have q := sum_le_sum (s:=univ) (fun i _ => le_trans (dom i) (stopped lo hi (T i) n (time i)))
    simpa only [sum_const,card_univ,nsmul_eq_mul] using q
  let a := p*h/(2*n)
  have nn : 0<(2:ℝ)*n := by positivity
  have e : a*(2*n)=p*h := div_mul_cancel₀ _ nn.ne'
  have q := mul_le_mul_of_nonneg_left (avg a) nn.le
  rw [←e] at q ⊢
  linarith only [q]

theorem pair_cut {mass conn sep arms : ℝ} {t : ℝ} (p : 0<t) (r : ℕ)
    (h : mass ≤ conn+sep) (q : (t^2)^r*sep ≤ arms) :
    mass ≤ conn+arms/(t^2)^r := by
  exact le_trans h (add_le_add_left ((le_div_iff (by positivity : 0<(t^2)^r)).mpr
    (by rw [mul_comm];exact q)) _)

theorem slab {m g ir localIR rest t : ℝ} (r s : ℕ)
    (p : 0<t) (u : 0≤g) (a : g^2 ≤ ir + rest/(t^2)^r)
    (b : m^2 ≤ localIR + g/t^s) :
    (m^2-localIR)*t^s ≤ g ∧ (0≤m^2-localIR → ((m^2-localIR)*t^s)^2 ≤ ir+rest/(t^2)^r) := by
  have v : (m^2-localIR)*t^s ≤ g := (le_div_iff (by positivity : 0<t^s)).mp (by linarith only [b])
  refine ⟨v,fun h => le_trans ?_ a⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr v) (add_nonneg u (mul_nonneg h (pow_nonneg p.le s)))]

#print axioms two_arms
#print axioms pair_cut
#print axioms slab
end Fold154
