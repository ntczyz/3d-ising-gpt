import Fold152Pair
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I E O : Type*} [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E] [Fintype O]
local notation "S" => Finset I

def mixture (p f : O → ℝ) := ∑ x, p x*f x

theorem mixture_in {p f : O → ℝ} {a b : ℝ} (hp : ∀ x,0≤p x) (norm : (∑ x,p x)=1)
    (bounds : ∀ x,a≤f x ∧ f x≤b) : a ≤ mixture p f ∧ mixture p f ≤ b := by
  have l := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (bounds x).1 (hp x))
  have r := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (bounds x).2 (hp x))
  rw [←sum_mul,norm,one_mul] at l
  rw [←sum_mul,norm,one_mul] at r
  exact ⟨l,r⟩

theorem ising_read (t : O → E → Term I) (A : S) (evenA : Even A.card)
    (H : S → ℝ) (fixed : ∀ x,system (t x) true=H)
    (p q : O → ℝ) (hp : ∀ x,0≤p x) (np : (∑ x,p x)=1)
    (hq : ∀ x,0≤q x) (nq : (∑ x,q x)=1)
    (read err : ℝ)
    (residual : |read-mixture p (fun x => mean (system (t x) false) (chi A))| ≤ err) :
    |read-mixture q (fun x => mean (system (t x) false) (chi A))| ≤
      (∑ i∈A,mean H (spin i))^2/2+err := by
  let f := fun x => mean (system (t x) false) (chi A)
  have b (x) : mean H (chi A)-(∑ i∈A,mean H (spin i))^2/2≤ f x ∧ f x≤mean H (chi A) := by
    obtain ⟨u,v⟩ := ising_even_simple (t x) A evenA
    rw [fixed x] at u v
    exact ⟨sub_le_comm.mp v,sub_nonneg.mp u⟩
  obtain ⟨lp,rp⟩ := mixture_in hp np b
  obtain ⟨lq,rq⟩ := mixture_in hq nq b
  change |read-mixture p f| ≤ err at residual
  change |read-mixture q f| ≤ _
  rw [abs_le] at residual ⊢
  constructor <;> linarith

theorem high_temp_rate {M r err actual : ℝ} (n d : ℕ)
    (m : |M| ≤ (n:ℝ)*(6/5)*r^d)
    (p : actual ≤ M^2/2+err) :
    actual ≤ (18/25)*(n:ℝ)^2*r^(2*d)+err := by
  have h := pow_le_pow_left (abs_nonneg M) m 2
  rw [sq_abs] at h
  rw [mul_comm 2 d,pow_mul]
  linarith only [p,h]

#print axioms ising_read
#print axioms high_temp_rate
end Fold152
