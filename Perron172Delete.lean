import Perron172Full
open Gate165 Modes171 Finset Classical
open scoped BigOperators
noncomputable section
namespace Perron172
variable {I : Type} [Fintype I] [LinearOrder I]

def neg (x : State I) := xorState (fun _ => true) x
theorem invol : Function.Involutive (neg (I:=I)) := shift _

theorem reflected (T : State I → State I → ℝ) (f : Tensor I) (L : ℝ)
    (s : ∀ x y,T (neg x) (neg y)=T x y) (e : ∀ i,act T f i=L*f i)
    (x : State I) : act T (fun y => f y+f (neg y)) x = L*(f x+f (neg x)) := by
  have q := e (neg x)
  rw [act,←Equiv.sum_comp (Equiv.ofBijective _ invol.bijective)] at q
  change (∑ y,T (neg x) (neg y)*f (neg y))=L*f (neg x) at q
  simp only [s] at q
  rw [act,mul_add,←e,←q]
  simp only [act,mul_add,sum_add_distrib]

theorem delete {T : State I → State I → ℝ} {f : Tensor I} {L : ℝ}
    (hs : ∀ i j,T i j=T j i) (hp : ∀ i j,0<T i j) (hf : ∀ i,0<f i)
    (eig : ∀ i,act T f i=L*f i)
    (H : Finset (State I)) (k : State I)
    (h : 0<∑ x ∈ H,chi k x*f x) (g : Tensor I) (u : ∃ i,g i≠0)
    (lost : ∑ x ∈ H,chi k x*g x=0) :
    (∑ i,∑ j,T i j*g i*g j)<L*(∑ i,g i^2) := by
  apply lt_of_le_of_ne (sub_nonneg.mp (Ray172.nonneg hs hp hf eig g))
  intro eq
  obtain ⟨c,d⟩ := (Ray172.eq_zero_iff hs hp hf eig g).mp (sub_eq_zero.mpr eq.symm)
  have j : c*(∑ x ∈ H,chi k x*f x)=0 := by
    rw [mul_sum,←lost]
    refine sum_congr rfl (fun x _ => ?_)
    rw [d];ring
  have y := (mul_eq_zero.mp j).resolve_right h.ne'
  obtain ⟨i,v⟩ := u
  exact v (by rw [d,y,zero_mul])

variable {E : Type} [Fintype E] [DecidableEq E] (l r : E → I)
def layerT (t K : ℝ) := transfer (horizontal l r t) (energyT K)

theorem physical (t K : ℝ) (p : 0<t) (u : t<1) :
    (∀ i j,layerT l r t K i j=layerT l r t K j i) ∧
    (∀ i j,0<layerT l r t K i j) ∧
    (∀ i j,layerT l r t K (neg i) (neg j)=layerT l r t K i j) := by
  have e (x : State I) : 0<horizontal l r t x := by
    refine prod_pos (fun i _ => ?_)
    cases x (l i) <;> cases x (r i) <;> norm_num [spin] <;> linarith
  have m (x : State I) : horizontal l r t (neg x)=horizontal l r t x := by
    apply prod_congr rfl
    intro i _
    simp only [neg,xorState,spin_xor,show spin true=(-1:ℝ) from rfl]
    ring
  refine ⟨?_,?_,?_⟩
  · intro i j
    have w : xorState i j=xorState j i := funext (fun _ => Bool.xor_comm _ _)
    unfold layerT transfer
    rw [w]
    ring
  · intro i j
    exact mul_pos (mul_pos (e i) (prod_pos (fun _ _ => Real.exp_pos _))) (e j)
  · intro i j
    have w : xorState (neg i) (neg j)=xorState i j := by
      funext a
      simp only [neg,xorState]
      cases i a <;> cases j a <;> rfl
    unfold layerT transfer
    rw [m,m,w]

theorem cannot_omit (t K L : ℝ) (p : 0<t) (u : t<1) (kpos : 0<K)
    (a : I) (connected : ∀ v,Path172.Reach l r a v) (f : Tensor I)
    (hf : ∀ i,0<f i) (eig : ∀ i,act (layerT l r t K) f i=L*f i)
    (H : Finset (State I)) (c : closed H) (live : H.Nonempty)
    (k : State I) (even : Even (occupied k).card)
    (g : Tensor I) (nz : ∃ i,g i≠0) (lost : ∑ x ∈ H,chi k x*g x=0) :
    (∑ i,∑ j,layerT l r t K i j*g i*g j)<L*(∑ i,g i^2) := by
  obtain ⟨s,h,b⟩ := physical l r t K p u
  let F : Tensor I := fun i => f i+f (neg i)
  have pos (i) : 0<F i := add_pos (hf i) (hf _)
  have flip (i) : F (neg i) = F i := by simp only [F,invol i,add_comm]
  have e : ∀ i,act (layerT l r t K) F i=L*F i := reflected _ _ _ b eig
  have strict := restricted_main l r t K L p kpos a connected F pos flip e
    (ray_top _ _ _ s h pos e) H c live k even
  exact delete s h pos e H k strict g nz lost

#print axioms reflected
#print axioms delete
#print axioms physical
#print axioms cannot_omit
end Perron172
