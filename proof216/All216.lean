import Atom216
set_option autoImplicit false
namespace AllOrders216
open Finset Filter
noncomputable section

theorem perPinAll {X : Type*} (x b : X→ℝ) (A : ℝ) (ha : 1≤A) (a : X→ℕ→ℝ)
    (p : ∀i,0≤x i ∧ x i≤1 ∧ minFault (x i)≤b i ∧
      b i≤minFault (x i)+A*(x i)^5 ∧ b i≤1/2)
    (c : ∀ε:ℝ,0<ε→∀ᶠ N in atTop,∀i,|a i N-b i|≤ε) (ε:ℝ) (e:0<ε) :
    ∀ᶠ N in atTop,∀ n,∀ f:ℕ→X,
      |(∏i∈range n,(1-clipped (minFault (x (f i)))
        (min (1/2) (minFault (x (f i))+A*x (f i)^5)) (a (f i) N)))-
       (∏i∈range n,(1-b (f i)))|≤ε := by
  let δ := min 1 (ε/(2*A))
  have g : 0<A := by linarith
  have v : 0<δ := by dsimp only [δ]; positivity
  have u : δ≤1 := min_le_left _ _
  have w : δ≤ε/(2*A) := min_le_right _ _
  have y : 2*A*δ^2≤ε := by
    have j : δ^2≤δ := by nlinarith
    linarith only [(le_div_iff (by positivity)).mp w,
      mul_le_mul_of_nonneg_left j (show 0≤2*A by positivity)]
  filter_upwards [c (A*δ^5) (by positivity)] with N hn n f
  have t (i : ℕ) : 0≤ 1-b (f i) := by
    obtain ⟨_,_,_,_,r⟩ := p (f i)
    linarith
  apply le_trans _ (mul_le_of_le_one_right e.le
    (show 1-(∏i∈range n,(1-b (f i)))≤1 by
      exact sub_le_self _ (prod_nonneg (fun i _ => t i))))
  apply perPin n _ _ ε e.le
  intro i _
  obtain ⟨j,k,l,r,o⟩ := p (f i)
  have z := (minFault_bound _ j k).1.trans l
  obtain ⟨a0,a1,h⟩ := positiveRelative _ _ _ _ _ δ j k l r o (hn (f i)) v (le_refl _) g.le
  refine ⟨by linarith,by linarith,t i,by linarith,?_⟩
  rw [sub_sub_sub_cancel_left,sub_sub_cancel,abs_sub_comm]
  exact h.trans (mul_le_mul_of_nonneg_right y z)

def combined (k : ℕ) (C : ℝ) (L : ℕ) (center a : ℝ) :=
  if L<k then center else if k=0 then a else clipped (center-C/k) (center+C/k) a

theorem combined_err (k L : ℕ) (C a b center : ℝ) (h : (k:ℝ)*|b-center|≤C) :
    (k:ℝ)*|combined k C L center a-b|≤2*C ∧
    (k≤L→|combined k C L center a-b|≤|a-b|) := by
  have z : 0≤C := (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)).trans h
  unfold combined
  by_cases t : L<k
  · rw [if_pos t,abs_sub_comm]
    exact ⟨by linarith,fun o => by omega⟩
  rw [if_neg t]
  by_cases p : k=0
  · rw [if_pos p,p,Nat.cast_zero,zero_mul]
    exact ⟨by positivity,fun _ => le_refl _⟩
  rw [if_neg p]
  have j : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have g := abs_le.mp ((le_div_iff j).mpr (by rw [mul_comm];exact h) :
    |b-center|≤C/k)
  have r := (clipping a b (center-C/k) (center+C/k) (by linarith)
    (by linarith)).2.2
  refine ⟨?_,fun _ => r.trans (min_le_right _ _)⟩
  apply le_trans (mul_le_mul_of_nonneg_left (r.trans (min_le_left _ _)) j.le)
  field_simp
  exact le_of_eq (by ring)

theorem allOrders {X : Type*} (k : X→ℕ) (a : X→ℕ→ℝ) (b : X→ℝ) (C : ℝ)
    (h : ∀n,∀ ε : ℝ,0<ε → ∀ᶠ N in atTop, ∀ x, k x ≤ n → |a x N-b x|≤ε)
    (l : ∀N x, (k x:ℝ) * |a x N-b x|≤ C) (ε : ℝ) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ x, |a x N-b x|≤ε := by
  obtain ⟨n,r⟩ := exists_nat_gt (C/ε)
  filter_upwards [h n ε e] with N hn x
  by_cases u : k x≤n
  · exact hn x u
  have z : (n:ℝ)<k x := by exact_mod_cast (show n<k x by omega)
  have g : (0:ℝ)<k x := lt_of_le_of_lt (Nat.cast_nonneg _) z
  exact le_of_mul_le_mul_left ((l N x).trans ((div_lt_iff e).mp (r.trans z)).le) g

theorem arbitraryScale {X : Type*} (k : X→ℕ) (C : ℝ) (L : ℕ→ℕ) (b center : X→ℝ)
    (a : X→ℕ→ℝ) (h : ∀x,(k x:ℝ)*|b x-center x|≤C)
    (approx : ∀n,∀ ε:ℝ,0<ε→∀ᶠ N in atTop,∀x,k x≤n→|a x N-b x|≤ε)
    (grow : ∀n,∀ᶠ N in atTop,n≤L N) (ε : ℝ) (e : 0<ε) :
    ∀ᶠ N in atTop,∀ x,|combined (k x) C (L N) (center x) (a x N)-b x|≤ε := by
  apply allOrders k (fun x N => combined (k x) C (L N) (center x) (a x N)) b (2*C) _
    (fun N x => (combined_err _ _ _ (a x N) _ _ (h x)).1) ε e
  intro n r hr
  filter_upwards [grow n,approx n r hr] with N hn hy x hx
  exact ((combined_err _ _ _ _ _ _ (h x)).2 (hx.trans hn)).trans (hy x hx)

#print axioms perPinAll
#print axioms combined_err
#print axioms allOrders
#print axioms arbitraryScale
end
end AllOrders216
