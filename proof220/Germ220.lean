import Family220
set_option autoImplicit false
namespace Lattice220
open Filter Finset
open scoped Topology
variable {I : Type} [Fintype I]

theorem lowerScale (t : ℝ) (p : 0<t) (q : t<1) (x : ℕ→ℝ) (d e : ℕ)
    (w : d≤e) (c : ℝ) (u : Tendsto (fun n=>x n/(t^n)^e) atTop (𝓝 c)) :
    Tendsto (fun n=>x n/(t^n)^d) atTop (𝓝 ((0:ℝ)^(e-d)*c)) := by
  apply Tendsto.congr' _ (((tendsto_pow_atTop_nhds_zero_of_lt_one p.le q).pow (e-d)).mul u)
  apply eventually_atTop.mpr
  refine ⟨0,?_⟩
  intro n _
  change (t^n)^(e-d)*(x n/(t^n)^e)=x n/(t^n)^d
  rw [pow_sub₀ _ (pow_ne_zero _ p.ne') w]
  rw [mul_right_comm,mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ p.ne')),div_eq_mul_inv]

def jetEstimate (t : ℝ) (k : ℕ) (Q F : (I→ℝ)→ℝ) : Prop :=
  ∀B:ℕ,0<B→∀x:ℕ→I→ℝ,(∀i,∃c,Tendsto (fun n=>x n i/(t^n)^B) atTop (𝓝 c))→
    Tendsto (fun n=>(F (x n)-Q (x n))/(t^n)^(B*k)) atTop (𝓝 0)

def germZero (P : (I→ℝ)→Prop) (F : (I→ℝ)→ℝ) :=
  ∀x:ℕ→I→ℝ,(∀i,Tendsto (fun n=>x n i) atTop (𝓝 0))→
    (∀ᶠn in atTop,P (x n))→(∀ᶠn in atTop,F (x n)=0)

theorem nonflat (t : ℝ) (p : 0<t) (q : t<1)
    (d : I→ℕ) (pos : ∀i,1≤d i) (P : (I→ℝ)→Prop) (h : realised t d P)
    (S : Finset (I→ℕ)) (a : (I→ℕ)→ℝ) (v : I→ℕ) (hv : v∈S) (nz : ∀u∈S,a u≠0)
    (k : ℕ) (deg : cost (fun i=>d i+1) v ≤ k)
    (F : (I→ℝ)→ℝ) (j : jetEstimate t k (evalP S a) F) : ¬germZero P F := by
  obtain ⟨B,b,x,D,L,l,jd,r,steps,s⟩ := separating_family t d P h p q S a v hv nz
  have bound : ∀i,∃c,Tendsto (fun n=>x n i/(t^n)^B) atTop (𝓝 c) := by
    intro i
    obtain ⟨e,c,qe,y⟩ := steps i
    have w : B≤e := le_trans (by simpa using Nat.mul_le_mul_left B (pos i)) qe
    exact ⟨_,lowerScale t p q (fun n=>x n i) _ _ w c y⟩
  have near : ∀i,Tendsto (fun n=>x n i) atTop (𝓝 0) := by
    intro i
    obtain ⟨c,y⟩ := bound i
    simpa only [pow_zero,div_one,Nat.sub_zero,zero_pow b.ne',zero_mul] using
      lowerScale t p q (fun n=>x n i) 0 B (Nat.zero_le _) c y
  have w := le_trans jd (Nat.mul_le_mul_left B deg)
  have e := lowerScale t p q (fun n=>F (x n)-evalP S a (x n)) D _ w _ (j B b x bound)
  simp only [mul_zero,sub_div] at e
  intro zero
  apply remainder_nonzero (fun n=>F (x n)/(t^n)^D) _ L l s e
  filter_upwards [zero x near r] with n h0
  rw [h0,zero_div]

#print axioms lowerScale
#print axioms nonflat
end Lattice220
