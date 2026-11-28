import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace MarkedMatchgate15
def h0 (x : ℝ) := 1+6*x^2+16*x^3+9*x^4
def h4 (x : ℝ) := x*(1+x)^2*(x^2+6*x+1)
def defect (x : ℝ) := 4*x^3*(1-x)^6
def gap (x : ℝ) := 1+8*x-332*x^2+2184*x^3-5058*x^4+7384*x^5-
  5020*x^6+2200*x^7-343*x^8
theorem algebra (x : ℝ) : h0 x * h4 x - 88*defect x=x*gap x := by
  unfold h0 h4 defect gap; ring
def lo (u v : ℝ) := 500246412961*u^0*v^8 +
  4553967345576*u^1*v^7 +
  14711170374972*u^2*v^6 +
  23514473481176*u^3*v^5 +
  20360598580902*u^4*v^4 +
  9330419538968*u^5*v^3 +
  1913968438140*u^6*v^2 +
  98972610792*u^7*v^1 +
  11826690689*u^8*v^0
def hi (u v : ℝ) := 11826690689*u^0*v^8 +
  67369242512*u^1*v^7 +
  60777449150792*u^2*v^6 +
  543907582615584*u^3*v^5 +
  1476542505174480*u^4*v^4 +
  2647472783123584*u^5*v^3 +
  2979560428033792*u^6*v^2 +
  1890034447424512*u^7*v^1 +
  512252326872064*u^8*v^0
theorem bound (x : ℝ) (hx : 0<x) (hs : x<1) : 0<gap x := by
  by_cases h : 29*x≤4
  · have e : lo (29*x) (4-29*x) = 32784148919812096*gap x := by unfold lo gap; ring
    have hv : 0≤4-29*x := sub_nonneg.mpr h
    have hp : 0<lo (29*x) (4-29*x) := by unfold lo; positivity
    linarith
  · have e : hi (29*x-4) (29-29*x) = 76331544946441650390625*gap x := by unfold hi gap; ring
    have hu : 0≤29*x-4 := by linarith
    have hv : 0<29-29*x := by linarith
    have hp : 0<hi (29*x-4) (29-29*x) := by unfold hi; positivity
    linarith
theorem uniform (x : ℝ) (hx : 0<x) (hs : x<1) :
    0 < defect x / (h0 x*h4 x-defect x) ∧
    defect x / (h0 x*h4 x-defect x) < 1/87 := by
  have hg := mul_pos hx (bound x hx hs)
  rw [← algebra] at hg
  have h1 : 0<1-x := sub_pos.mpr hs
  have hd : 0<defect x := by unfold defect; positivity
  have hp : 0<h0 x*h4 x-defect x := by linarith
  constructor
  · exact div_pos hd hp
  · apply (div_lt_div_iff hp (by norm_num : (0:ℝ)<87)).mpr
    linarith
open scoped BigOperators in
theorem network_bound {S B : Type*} [Fintype S] [Fintype B]
    (u v : S → B → ℝ) (ext : S → ℝ) (c : ℝ)
    (hu : ∀ s b,0≤u s b) (he : ∀ s,0≤ext s)
    (h : ∀ s b, u s b≤c*v s b) :
    (∑ s, ext s*∏ b,u s b) ≤ c^(Fintype.card B)*(∑ s,ext s*∏ b,v s b) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro s _
  have hh : (∏ b,u s b) ≤ ∏ b,c*v s b :=
    Finset.prod_le_prod (fun b _ => hu s b) (fun b _ => h s b)
  rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ] at hh
  calc
    _ ≤ ext s*(c^Fintype.card B*∏ b,v s b) := mul_le_mul_of_nonneg_left hh (he s)
    _ = _ := by ring
end MarkedMatchgate15
