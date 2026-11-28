import Bulk51
namespace Channel52

def response {K : Type*} [Field K] (l s : K) := s/(l-s)

theorem paired {K : Type*} [Field K] (l s t delta : K)
    (ht : s*t=delta) (hs : l-s ≠ 0) (hu : l-t ≠ 0) :
    response l s + response l t =
    -1 + (l^2-delta)/((l-s)*(l-t)) := by
  unfold response
  rw [←ht]
  field_simp [hs,hu]; ring

-- A complement-even, zero-mean coefficient of the product eigenprojectors.
theorem even_channel {K ι : Type*} [Field K] [Fintype ι]
    (e : ι ≃ ι) (l delta : K) (s w : ι → K)
    (mate : ∀ i, s i*s (e i)=delta)
    (parity : ∀ i, w (e i)=w i) (mean : ∑ i, w i=0)
    (regular : ∀ i, l-s i ≠ 0) :
    2*(∑ i, w i * response l (s i)) =
    (l^2-delta)*∑ i, w i/((l-s i)*(l-s (e i))) := by
  have perm := e.sum_comp (fun i => w i*response l (s i))
  simp only [parity] at perm
  calc
    _ = (∑ i, w i*response l (s i)) + ∑ i, w i*response l (s (e i)) := by rw [perm]; ring
    _ = ∑ i, w i*(response l (s i)+response l (s (e i))) := by simp [mul_add,Finset.sum_add_distrib]
    _ = ∑ i, (-w i+(l^2-delta)*(w i/((l-s i)*(l-s (e i))))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [paired l (s i) (s (e i)) delta (mate i) (regular i) (regular (e i))]
      ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,mean,neg_zero,zero_add,Finset.mul_sum]

theorem cross_balance {K : Type*} [Field K] (h a b c d : K) :
    (h^2)^2*((h*a)*(h*b)*(h*c)*(h*d)) =
    (h^2*a)*(h^2*b)*(h^2*c)*(h^2*d) := by ring
end Channel52
namespace Channel52
-- u and v denote lambda I and the intermediate matrices are b,c.
-- The commuting resolvent equations are supplied in right-multiplied form.
theorem operator_pair {A : Type*} [Ring A] (u b c r t : A)
    (ub : u*b=b*u) (bc : b*c=c*b) (den : (u-b)*(u-c)=(u-c)*(u-b))
    (hr : r*(u-b)=b) (ht : t*(u-c)=c) (uc : u*c=c*u) :
    (r+t+1)*((u-b)*(u-c)) = u*u-b*c := by
  have a : r*((u-b)*(u-c))=b*(u-c) := by rw [← mul_assoc,hr]
  have e : t*((u-b)*(u-c))=c*(u-b) := by rw [den,← mul_assoc,ht]
  simp only [add_mul,one_mul,a,e]
  simp only [sub_mul,mul_sub,ub,uc,bc]
  abel
end Channel52
