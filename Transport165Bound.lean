import Transport165
open Finset
open scoped BigOperators
noncomputable section
namespace Transport165
variable {I J : Type*} [Fintype I] [DecidableEq J] {x : ℝ}

def discounted (x : ℝ) (w : I → ℝ) (m : J → I → Bool × Bool) (S : Finset J) (i : I) :=
  w i * ∏ j ∈ S, loss x (m j i)

theorem discount (h : 0<x) (g : x<1)
    (T : J → I ≃ I) (w : I → ℝ) (m : J → I → Bool × Bool)
    (p : ∀ i, 0≤w i) (a : ∀ j i, x*w i≤w (T j i)) (b : ∀ j i, x*w (T j i)≤w i)
    (self : ∀ j i, m j (T j i) = both (m j i))
    (rest : ∀ j k i, j≠k → m k (T j i) = m k i)
    (S : Finset J) :
    (∑ i, discounted x w m S i) ≤ eta x^S.card * ∑ i, w i := by
  induction S using Finset.induction_on with
  | empty => simp [discounted]
  | @insert j S nj ih =>
    have step (i : I) :
        discounted x w m (insert j S) i + discounted x w m (insert j S) (T j i) ≤
          eta x*(discounted x w m S i + discounted x w m S (T j i)) := by
      have same : (∏ k ∈ S, loss x (m k (T j i))) = ∏ k ∈ S, loss x (m k i) := by
        refine prod_congr rfl (fun k hk => ?_)
        rw [rest j k i (by rintro rfl; exact nj hk)]
      simp only [discounted,prod_insert nj,self,same]
      have e := mul_le_mul_of_nonneg_right (pair_loss h g (m j i) (p i) (p (T j i))
        (a j i) (b j i)) (prod_nonneg (s:=S) (fun k _ => (loss_pos h g (m k i)).le))
      simpa only [mul_assoc,add_mul,mul_add] using e
    refine le_trans (pair_sum (T j) _ _ _ step) ?_
    rw [card_insert_of_not_mem nj,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih ((d_range h g).1.trans (e_range h g).1).le

theorem amplitude (h : 0<x) (g : x<1)
    (T : J → I ≃ I) (w : I → ℝ) (m : J → I → Bool × Bool)
    (p : ∀ i, 0≤w i) (a : ∀ j i, x*w i≤w (T j i)) (b : ∀ j i, x*w (T j i)≤w i)
    (self : ∀ j i, m j (T j i) = both (m j i))
    (rest : ∀ j k i, j≠k → m k (T j i) = m k i)
    (S : Finset J) (z : I → ℝ) (bound : ∀ i, |z i|≤discounted x w m S i) :
    |∑ i, z i| ≤ eta x^S.card * ∑ i,w i := by
  exact (abs_sum_le_sum_abs z univ).trans
    ((sum_le_sum (fun i _ => bound i)).trans (discount h g T w m p a b self rest S))

theorem coefficient_cost {N : Type*} [Fintype N] {Z d : ℝ} (p : 0<Z) (q : 0<d)
    (c f : N → ℝ) (bound : ∀ i, |f i|≤d*Z) (e : Z=∑ i,c i*f i) :
    1/d ≤ ∑ i, |c i| := by
  have u : Z ≤ (∑ i, |c i|) * (d*Z) := by
    rw [sum_mul]
    calc
      Z = |∑ i,c i*f i| := by rw [←e,abs_of_pos p]
      _ ≤ ∑ i,|c i*f i| := abs_sum_le_sum_abs _ _
      _ ≤ _ := sum_le_sum (fun i _ => by
        rw [abs_mul];exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _))
  rw [div_le_iff q]
  apply le_of_mul_le_mul_right _ p
  rwa [one_mul,mul_assoc]

#print axioms discount
#print axioms amplitude
#print axioms coefficient_cost
end Transport165
