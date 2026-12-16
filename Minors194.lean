import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
/-! A finite set of limiting formal series which are independent over the
constants stays independent in a fixed finite window under coefficientwise
convergence. Pivoting avoids determinants and makes no uniform assumption
on the scalar coefficients of prospective relations. -/
namespace Minors194
open Finset Filter
open scoped BigOperators
noncomputable section
variable {I : Type*} [DecidableEq I]
abbrev Table (I : Type*) := ℕ → I → ℂ
def free (s : Finset I) (v : Table I) : Prop :=
  ∀ c : I → ℂ, (∀ j, ∑ i ∈ s, c i*v j i=0) → ∀ i∈s, c i=0
def window (s : Finset I) (N : ℕ) (v : Table I) : Prop :=
  ∀ c : I → ℂ, (∀ j<N, ∑ i ∈ s, c i*v j i=0) → ∀ i∈s, c i=0

def sweep (a : I) (p : ℕ) (v : Table I) : Table I :=
  fun j i => v p a*v j i-v j a*v p i

theorem combo (s : Finset I) (a : I) (p : ℕ) (v : Table I) (c : I → ℂ) (j : ℕ) :
    ∑ i ∈ s, c i*sweep a p v j i =
      v p a*(∑ i ∈ s,c i*v j i)-v j a*(∑ i ∈ s,c i*v p i) := by
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold sweep
  ring

theorem remove (s : Finset I) (a : I) (ha : a ∉ s) (p : ℕ) (v : Table I)
    (all : free (insert a s) v) (pivot : v p a≠0) :
    free s (sweep a p v) := by
  intro c eq i hi
  let scale := ∑ k ∈ s,c k*v p k
  let d : I → ℂ := fun k => if k=a then -scale else v p a*c k
  have dd (k) (hk : k∈s) : d k=v p a*c k := if_neg (by intro e;exact ha (e ▸ hk))
  have z (j) : ∑ k ∈ insert a s, d k*v j k=0 := by
    rw [sum_insert ha]
    have rest : ∑ k ∈ s,d k*v j k=v p a*(∑ k ∈ s,c k*v j k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [dd k hk,mul_assoc]
    rw [rest,show d a= -scale by simp [d]]
    have e := eq j
    rw [combo] at e
    dsimp only [scale]
    linear_combination e
  have h := all d z i (mem_insert_of_mem hi)
  rw [dd _ hi] at h
  exact (mul_eq_zero.mp h).resolve_left pivot

theorem restore (s : Finset I) (a : I) (ha : a ∉ s) (p N : ℕ) (v : Table I)
    (tail : window s N (sweep a p v)) (pivot : v p a≠0) :
    window (insert a s) (max N (p+1)) v := by
  intro c eq
  have z (j) (hj : j<max N (p+1)) :
      ∑ i ∈ s, c i*v j i= -(c a*v j a) := by
    have e := eq j hj
    rw [sum_insert ha,add_comm] at e
    exact eq_neg_of_add_eq_zero_left e
  have hp : p<max N (p+1) := by omega
  have zeros : ∀ i∈s, c i=0 := by
    apply tail c
    intro j hj
    rw [combo,z j (by omega),z p hp]
    ring
  intro i hi
  rcases mem_insert.mp hi with rfl|hi'
  · have e := eq p hp
    rw [sum_insert ha,sum_eq_zero (fun k hk => by rw [zeros k hk,zero_mul]),add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right pivot
  · exact zeros i hi'

theorem stable {A : Type*} (l : Filter A) (s : Finset I)
    (v : Table I) (u : A → Table I) (h : free s v)
    (conv : ∀ j i, Tendsto (fun n => u n j i) l (nhds (v j i))) :
    ∃ N, ∀ᶠ n in l, window s N (u n) := by
  induction s using Finset.induction_on generalizing v u with
  | empty => exact ⟨0,eventually_of_forall (fun _ _ _ _ hi => (not_mem_empty _ hi).elim)⟩
  | @insert a s ha ih =>
    have existsPivot : ∃ p, v p a≠0 := by
      by_contra! zero
      let e : I → ℂ := fun i => if i=a then 1 else 0
      have he (j) : ∑ i ∈ insert a s, e i*v j i=0 := by
        simp [e,ite_mul,zero]
      exact one_ne_zero (show (1:ℂ)=0 by simpa [e] using h e he a (mem_insert_self a s))
    obtain ⟨p,hp⟩ := existsPivot
    obtain ⟨N,hN⟩ := ih _ (fun n => sweep a p (u n)) (remove s a ha p v h hp)
      (fun j i => ((conv p a).mul (conv j i)).sub ((conv j a).mul (conv p i)))
    refine ⟨max N (p+1),?_⟩
    filter_upwards [hN,(conv p a).eventually_ne hp] with n tail ne
    exact restore s a ha p N (u n) tail ne

theorem eventual_full (s : Finset I) (v : Table I) (u : ℕ → Table I) (h : free s v)
    (conv : ∀ j i, Tendsto (fun L => u L j i) atTop (nhds (v j i))) :
    ∀ᶠ L in atTop, window s L (u L) := by
  obtain ⟨N,hN⟩ := stable atTop s v u h conv
  filter_upwards [hN,eventually_ge_atTop N] with L hL le
  intro c hc
  exact hL c (fun j hj => hc j (hj.trans_le le))

#print axioms combo
#print axioms remove
#print axioms restore
#print axioms stable
#print axioms eventual_full
end
end Minors194
