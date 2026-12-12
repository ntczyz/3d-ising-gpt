import Ratio173Vector
open Gate165 Modes171 Perron172 Finset Classical
open scoped BigOperators
noncomputable section
namespace Ratio173
variable {I E : Type} [Fintype I] [LinearOrder I] [Fintype E] [DecidableEq E]

theorem eigen_flip {T : State I → State I → ℝ} {f : Tensor I} {L : ℝ}
    (s : ∀ i j,T i j=T j i) (hp : ∀ i j,0<T i j)
    (b : ∀ i j,T (neg i) (neg j)=T i j) (hf : ∀ i,0<f i)
    (eig : ∀ i,act T f i=L*f i) (i : State I) : f (neg i)=f i := by
  let F : Tensor I := fun x => f x+f (neg x)
  have pos (x) : 0<F x := add_pos (hf x) (hf _)
  have e : ∀ x,act T F x=L*F x := reflected _ _ _ b eig
  have z : L*(∑ x,f x^2) - (∑ x,∑ j,T x j*f x*f j)=0 := by
    apply sub_eq_zero.mpr
    rw [mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    calc
      _ = f x * act T f x := by rw [eig];ring
      _ = _ := by
        rw [act,mul_sum]
        exact sum_congr rfl (fun j _ => by ring)
  obtain ⟨c,d⟩ := (Ray172.eq_zero_iff s hp pos e f).mp z
  have flip : F (neg i)=F i := by simp only [F,invol i,add_comm]
  rw [d (neg i),d i,flip]

variable (l r : E → I)
theorem lower_bound (t K L : ℝ) (p : 0<t) (u : t<1) (g : 0<K)
    (a : I) (connected : ∀ v,Path172.Reach l r a v)
    (f : Tensor I) (hf : ∀ i,0<f i) (eig : ∀ i,act (layerT l r t K) f i=L*f i)
    (H : Finset (State I)) (c : closed H) (k : State I)
    (s : Finset E) (boundary : ∀ x : State I,(∏ i ∈ s,spin (x (l i))*spin (x (r i)))=chi x k) :
    t^s.card * (∑ x ∈ H,f x) ≤ ∑ x ∈ H,chi k x * f x := by
  obtain ⟨sym,h,b⟩ := physical l r t K p u
  have pos : 0<L := by
    have m : 0<L*f (nilState I) := by
      rw [←eig,act]
      exact sum_pos (fun j _ => mul_pos (h _ _) (hf j)) ⟨nilState I,mem_univ _⟩
    exact pos_of_mul_pos_left m (hf _).le
  refine quantitative l r t K L p u g pos f ?_ eig H c k s boundary
  refine extremal (top_transform _ _ _ (ray_top _ _ _ sym h hf eig))
    (eigen_transform eig) ?_ (nilState I) (const_mode f hf) ?_
  · exact fun i j => sum_nonneg (fun x _ => mul_nonneg
      (mul_nonneg (all_nn l r t p _) (plus K g _).le) (all_nn l r t p _))
  · intro j
    by_cases y : Even (occupied j).card
    · exact Or.inl (front l r t K p g a connected j y)
    · exact Or.inr (odd_zero f (eigen_flip sym h b hf eig) j y)

#print axioms eigen_flip
#print axioms lower_bound
end Ratio173
