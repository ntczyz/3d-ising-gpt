import Perron172Transform
import Ray172
open Gate165 Modes171 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Perron172
variable {I : Type} [Fintype I] [LinearOrder I]

theorem ray_top (T : State I → State I → ℝ) (f : Tensor I) (L : ℝ)
    (hs : ∀ i j,T i j=T j i) (hp : ∀ i j,0<T i j) (hf : ∀ i,0<f i)
    (he : ∀ i,act T f i=L*f i) : top T L := by
  intro g
  have q := sub_nonneg.mp (Ray172.nonneg hs hp hf he g)
  simp only [form,act,mul_sum]
  rw [mul_sum] at q
  apply le_trans _ q
  exact le_of_eq (sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))

theorem odd_zero (f : Tensor I) (flip : ∀ x,f (xorState (fun _ => true) x)=f x)
    (k : State I) (j : ¬ Even (occupied k).card) : walsh f k=0 := by
  let a : State I := fun _ => true
  have g : chi a k=(-1:ℝ) := by
    let m := (occupied k).card / 2
    have z : (occupied k).card≠m+m := fun u => j ⟨m,u⟩
    have w : (occupied k).card=2*m+1 := by dsimp only [m] at z ⊢; omega
    simp only [chi,sign,a,spin,if_true,prod_const,w,pow_add,pow_mul]
    norm_num
  have q := Equiv.sum_comp (Equiv.ofBijective _ (shift a).bijective) (fun x => chi x k*f x)
  change (∑ x,chi (xorState a x) k*f (xorState a x))=∑ x,chi x k*f x at q
  have e : ∀ x,f (xorState a x)=f x := flip
  simp only [mul_chi,g,e,neg_one_mul,neg_mul,one_mul,sum_neg_distrib] at q
  unfold walsh
  linarith

theorem const_mode (f : Tensor I) (hf : ∀ i,0<f i) : 0<walsh f (nilState I) := by
  have e : occupied (nilState I)=∅ := by simp [occupied,nilState]
  simp only [walsh,chi,sign,e,prod_empty,one_mul]
  exact sum_pos (fun i _ => hf i) ⟨nilState I,mem_univ _⟩

theorem plus (K : ℝ) (p : 0<K) (k : State I) : 0<walsh (energyT K) k := by
  rw [fourier_edge]
  apply prod_pos
  intro i _
  have u : 0<exp K-exp (-K) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  split
  · rw [sinh_eq];positivity
  · rw [cosh_eq];positivity

variable {E : Type} [Fintype E] [DecidableEq E] (l r : E → I)
theorem front (t K : ℝ) (p : 0<t) (g : 0<K)
    (a : I) (connected : ∀ v,Path172.Reach l r a v)
    (k : State I) (h : Even (occupied k).card) :
    0<fourier (horizontal l r t) (energyT K) (nilState I) k := by
  apply sum_pos'
  · exact fun j _ => mul_nonneg (mul_nonneg (all_nn l r t p _) (plus K g j).le) (all_nn l r t p _)
  · refine ⟨nilState I,mem_univ _,?_⟩
    have u (x : State I) : xorState (nilState I) x=x := by funext i; simp [xorState,nilState]
    have z : Even (occupied (nilState I)).card := by simp [occupied,nilState]
    rw [u,u]
    exact mul_pos (mul_pos (strict_even l r t p a connected _ z) (plus K g _))
      (strict_even l r t p a connected k h)

theorem restricted_main (t K L : ℝ) (p : 0<t) (g : 0<K) (a : I)
    (connected : ∀ v,Path172.Reach l r a v) (f : Tensor I) (hf : ∀ i,0<f i)
    (flip : ∀ x,f (xorState (fun _ => true) x)=f x)
    (eq : ∀ i,act (transfer (horizontal l r t) (energyT K)) f i=L*f i)
    (ht : top (transfer (horizontal l r t) (energyT K)) L)
    (H : Finset (State I)) (c : closed H) (u : H.Nonempty)
    (k : State I) (h : Even (occupied k).card) : 0 < ∑ x ∈ H,chi k x*f x := by
  apply required _ _ f (top_transform _ _ _ ht) (eigen_transform eq)
    _ (nilState I) (const_mode f hf) _ H c u k
  · unfold fourier
    have w := front l r t K p g a connected k h
    unfold fourier at w
    have d (x y : State I) : xorState x y=xorState y x := funext (fun _ => Bool.xor_comm _ _)
    suffices e : ∀ i,walsh (horizontal l r t) (xorState k i)*walsh (energyT K) i*
        walsh (horizontal l r t) (xorState i (nilState I))=
        walsh (horizontal l r t) (xorState (nilState I) i)*walsh (energyT K) i*
          walsh (horizontal l r t) (xorState i k) by simp only [e]; exact w
    intro i
    rw [d k i,d i (nilState I)];ring
  · exact fun i j => sum_nonneg (fun x _ => mul_nonneg
      (mul_nonneg (all_nn l r t p _) (plus K g _).le) (all_nn l r t p _))
  · intro j
    by_cases y : Even (occupied j).card
    · exact Or.inl (front l r t K p g a connected j y)
    · exact Or.inr (odd_zero f flip j y)

#print axioms ray_top
#print axioms odd_zero
#print axioms front
#print axioms restricted_main
end Perron172
