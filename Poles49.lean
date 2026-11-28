import Reciprocal48
namespace Poles49

-- Clear the newest denominator at order n BEFORE setting g=h^n to 1.
theorem newest_factor {K : Type*} [Field K] (h g b : K) (hg : g ≠ 0) (hg1 : g ≠ 1) :
    (1-g)*(1-1/g)*(-(1-h)*g*b/(1-g)^2)=(1-h)*b := by
  have hn : 1-g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg1)
  field_simp [hg,hn]; ring

-- A regularly multiplied lower-order contribution vanishes at the new root.
-- The equation is the cleared convolution BF=(B-B(z/h))/z after evaluation.
theorem first_pole_value {K : Type*} [Field K] (h b v t : K)
    (eqn : v + (1-(1:K))*t = (1-h)*b) (hh : h ≠ 1) (hb : b ≠ 0) :
    v ≠ 0 := by
  simp only [sub_self,zero_mul,add_zero] at eqn
  rw [eqn]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hh)) hb

-- Evaluation at a pole, after clearing the denominators of all older terms.
theorem leading_must_vanish {R K : Type*} [CommRing R] [Field K]
    (ev : R →+* K) (p top den older : R)
    (identity : p*top+den*older=0) (hd : ev den=0) (ht : ev top ≠ 0) :
    ev p=0 := by
  have eqn := congrArg ev identity
  simpa [map_add,map_mul,hd,ht] using eqn

-- Row differences force every eigenvector with vanishing first entry to vanish.
theorem propagate_zero {K : Type*} [Field K] (lam : K) (hn : lam ≠ 0)
    (u : ℕ → K) (k : ℕ → K) (u0 : u 0=0)
    (eqn : ∀ n, lam*(u n-u (n+1))=k n*∑ i ∈ Finset.range (n+1), u i) :
    ∀ n, u n=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact u0
    | succ m =>
      have prev : u m=0 := ih m (Nat.lt_succ_self m)
      have tail : (∑ i ∈ Finset.range (m+1), u i)=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact ih i (Finset.mem_range.mp hi)
      have e := eqn m
      rw [prev,tail,mul_zero,zero_sub,mul_neg,neg_eq_zero,mul_eq_zero] at e
      exact e.resolve_left hn
end Poles49

namespace Poles49
-- Difference of consecutive projected traces, with s=h^n.
theorem jacobi_diagonal {K : Type*} [Field K] (h s : K) :
    (h/(1-h)-h^2*s/(1-h^3*s^2))-(h/(1-h)-h*s/(1-h*s^2))
    = h*s/(1-h*s^2)-h^2*s/(1-h^3*s^2) := by ring

-- Leading projection coefficient cancels both height-difference denominators.
theorem trace_correction {K : Type*} [Field K] (h s : K)
    (a : 1-s ≠ 0) (b : 1-s*h ≠ 0) (c : 1-h ≠ 0) (d : 1-s^2*h ≠ 0) :
    (s*(1-h)/((1-s)*(1-s*h))) *
    (h*(1-s)*(1-s*h)/((1-h)*(1-s^2*h)))=s*h/(1-s^2*h) := by
  field_simp [a,b,c,d]
  ring

theorem jacobi_offdiag {K : Type*} [Field K] (h s : K)
    (a : 1-s ≠ 0) (b : 1-s*h ≠ 0) (c : 1-s^2 ≠ 0)
    (d : 1-s^2*h ≠ 0) (e : 1-s^2*h^2 ≠ 0) :
    (s*(1-h)/((1-s)*(1-s*h)))^2*h^2*(s*(1-s))^2 *
    ((1-s^2)/(1-s^2*h^2))*((1-s*h)/((1-s^2)*(1-s^2*h)))^2 =
    s^4*h^2*(1-h)^2/((1-s^2)*(1-s^2*h)^2*(1-s^2*h^2)) := by
  field_simp [a,b,c,d,e]
  ring
end Poles49

