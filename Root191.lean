import Charge191

/-! Close the marked norm at a deleted vertex, then insert the observed bond. -/
namespace Root191
open Charge191 Cut191 Green191 All191
noncomputable section

variable {M : Type*} [Fintype M] (join : M → M → M) (ok : M → M → Prop)
    {w : M → ℝ} (pos : ∀ i, 0≤w i) (sub : ∀ i j, w (join i j) ≤ w i + w j)

theorem fixed (P A T : M → ℝ)
    (eq : ∀ i, P i=A i-conv join ok T P i) :
    mass P ≤ mass A+mass T*mass P ∧
    mark w P ≤ mark w A+(mark w T*mass P+mass T*mark w P) := by
  have a := mass_sub A (conv join ok T P)
  have b := add_bound pos A (conv join ok T P)
  rw [←funext eq] at a b
  exact ⟨a.trans (add_le_add_left (mass_mul join ok T P) _),
    b.trans (add_le_add_left (convolution join ok pos sub T P) _)⟩

theorem one_step (m j : ℝ) (mj : 0≤m) (jj : 0≤j)
    (u : m ≤ 1+(cyclic N/(3*beta))*m)
    {c : ℝ} (hc : c=p ∨ c=p*s)
    (v : j ≤ (1+25/beta)*cost c F N/beta*m+(cyclic N/(3*beta))*j) :
    m ≤ beta ∧ j ≤ 25 := by
  have low := cycle_bound.2
  have h := cost_bound hc
  have e := mul_le_mul_of_nonneg_right low mj
  have f := mul_le_mul_of_nonneg_right low jj
  have g := mul_le_mul_of_nonneg_right h mj
  norm_num [beta] at u v e f ⊢
  constructor <;> linarith only [u,v,e,f,g]

theorem inverse (P A T : M → ℝ) (eq : ∀ i, P i=A i-conv join ok T P i)
    (a : mass A=1) (b : mark w A=0)
    (massT : mass T ≤ cyclic N/(3*beta))
    {c : ℝ} (hc : c=p ∨ c=p*s)
    (markT : mark w T ≤ (1+25/beta)*cost c F N/beta) :
    mass P ≤ beta ∧ mark w P ≤ 25 := by
  have h := fixed join ok pos sub P A T eq
  rw [a,b,zero_add] at h
  have u := mass_nonneg P
  have v := mark_nonneg pos P
  apply one_step _ _ u v _ hc
  · exact h.2.trans (add_le_add (mul_le_mul_of_nonneg_right markT u)
      (mul_le_mul_of_nonneg_right massT v))
  · exact h.1.trans (add_le_add_left (mul_le_mul_of_nonneg_right massT u) _)

theorem pinned (rho m j : ℝ) (r : 18/100 ≤ rho) (a : 0≤m) (b : 0≤j)
    (c : rho*m ≤ cyclic N/6)
    (d : rho*j ≤ (1+25/beta)*(cyclic N/6+F/2)) :
    m≤1/10 ∧ j≤312 := by
  have u := cycle_bound.2
  have v := F_bound_total.2.2
  have z := mul_le_mul_of_nonneg_right r a
  have k := mul_le_mul_of_nonneg_right r b
  norm_num [beta] at d u
  constructor <;> linarith only [c,d,u,v,z,k]

theorem bond (P A T : M → ℝ) (eq : ∀ i, P i=A i-conv join ok T P i)
    (a : mass A≤29/100) (b : mark w A≤313)
    (x : mass T≤cyclic N/6)
    (y : mark w T≤(1+25/beta)*(cyclic N/6+F/2)) :
    mass P ≤ 3/10 ∧ mark w P ≤ 340 := by
  have u := cycle_bound.2
  have v := F_bound_total.2.2
  norm_num [beta] at u y
  have q : mass T ≤ 33/2000 := by linarith only [x,u]
  have l : mark w T ≤ 56 := by linarith only [y,u,v]
  have h := fixed join ok pos sub P A T eq
  have e := mul_le_mul_of_nonneg_right q (mass_nonneg P)
  have f := mul_le_mul_of_nonneg_right q (mark_nonneg pos P)
  have g := mul_le_mul_of_nonneg_right l (mass_nonneg P)
  constructor <;> linarith only [a,b,h.1,h.2,e,f,g]

#print axioms fixed
#print axioms one_step
#print axioms inverse
#print axioms pinned
#print axioms bond
end
end Root191
