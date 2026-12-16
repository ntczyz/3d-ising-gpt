import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.Algebra.BigOperators.Ring
namespace Contact210
open Finset
open scoped BigOperators
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem end_apply (P Q : Module.End R V) (x : V) : (P*Q) x = P (Q x) := rfl

theorem free_resolvent (P : Module.End R V) {f b : V}
    (h : f=b+P f) (n : ℕ) :
    f=(∑ k ∈ range n, (P^k) b)+(P^n) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (P^n) f = (P^n) b + (P^(n+1)) f := by
      simpa only [map_add,pow_succ,end_apply] using congrArg (P^n) h
    rw [sum_range_succ,add_assoc,←e]
    exact ih

theorem scalar_run (T : Module.End R V) (a : R) (n : ℕ) (x : V) :
    ((a • T)^n : Module.End R V) x = a^n • (T^n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' T,pow_succ' a,end_apply,end_apply,
      LinearMap.smul_apply,ih,map_smul,mul_smul]

theorem all_lengths (T : Module.End R V) {a : R} {n : ℕ} (ha : a^n=0)
    {f b : V} (h : f=b+a • T f) :
    f=∑ k ∈ range n, a^k • (T^k) b := by
  have e := free_resolvent (a • T) h n
  simpa only [scalar_run,ha,zero_smul,add_zero] using e

theorem no_boundary (T : Module.End R V) {a : R} {n : ℕ} (ha : a^n=0)
    {f g b : V} (hf : f=b+a • T f) (hg : g=b+a • T g) : f=g :=
  (all_lengths T ha hf).trans (all_lengths T ha hg).symm

#print axioms free_resolvent
#print axioms scalar_run
#print axioms all_lengths
#print axioms no_boundary
end Contact210
