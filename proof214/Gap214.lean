import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Poisson202
namespace Boundary214
open Finset
noncomputable section

def radius (N : ℕ) : ℝ := 1-1/(2*N)
def scale (r : ℝ) (n : ℕ) := ((1-r)^2/r) * ((n:ℝ)*r^n)
def bump (r c : ℝ) (n : ℕ) := 1-(r^n-c)^2

theorem radius_bounds (N : ℕ) (hn : 1 ≤ N) :
    0 < radius N ∧ radius N < 1 ∧ 1/2 ≤ radius N ^ N := by
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have _p : 0 < (N:ℝ) := by linarith
  have a : 0 < 1/(2*(N:ℝ)) := by positivity
  have b : 1/(2*(N:ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  unfold radius
  refine ⟨by linarith,by linarith,?_⟩
  have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(1/(2*N:ℝ))) N
  rw [←sub_eq_add_neg,show (N:ℝ)* -(1/(2*N))= -1/2 by field_simp; ring] at h
  linarith

theorem bump_bounds (r c : ℝ) (n : ℕ) (h : 0≤r) (u : r≤1) (h1 : 0≤c) (h2 : c≤1) :
    0≤bump r c n ∧ bump r c n≤1 := by
  have a := pow_le_one n h u
  have b := pow_nonneg h n
  unfold bump
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1-(r^n-c) by linarith) (show 0 ≤ 1+(r^n-c) by linarith)]
  · linarith [sq_nonneg (r^n-c)]

theorem bernLower (x : ℝ) (h : 0 ≤ x) (u : x ≤ 1) (n : ℕ) :
    (1-x)^n*(1+n*x) ≤ 1 := by
  have l := sub_nonneg.mpr u
  apply le_trans (mul_le_mul_of_nonneg_left
    (one_add_mul_le_pow (show -2 ≤ x by linarith) n) (pow_nonneg l n))
  rw [← mul_pow]
  exact pow_le_one _ (by positivity) (by nlinarith)

theorem peak_close (N n : ℕ) (hN : 1≤N) (δ : ℝ)
    (small : (n:ℝ)-N ≤ δ*N/6) (hn : N ≤ n) : |radius N^N-radius N^n| ≤ δ/12 := by
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have _p : 0 < (N:ℝ) := by linarith
  obtain ⟨r,u,_⟩ := radius_bounds N hN
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one r.le u.le hn))]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.cast_add] at small
  rw [pow_add,←mul_one (radius N^N),mul_assoc,one_mul,←mul_sub]
  have a : 0 ≤ 1-radius N^d := sub_nonneg.mpr (pow_le_one _ r.le u.le)
  apply le_trans (mul_le_of_le_one_left a (pow_le_one _ r.le u.le))
  have q := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(2*N:ℝ)) by unfold radius at r; linarith) d
  rw [←sub_eq_add_neg] at q
  have b : (d:ℝ)*(1/(2*N)) ≤ δ/12 := by
    rw [mul_one_div,div_le_iff (by positivity)]
    linarith
  unfold radius
  linarith

theorem gap (N m d : ℕ) (δ : ℝ) (hn : 1≤N) (hd : 0<δ) (h : δ≤1)
    (hm : m≤N) (far : δ*N≤ (d:ℝ)) : δ/6 ≤ radius N^m-radius N^(m+d) := by
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have _p : 0 < (N:ℝ) := by linarith
  obtain ⟨r,u,a⟩ := radius_bounds N hn
  have b : δ/2 ≤ (d:ℝ)*(1/(2*N)) := by
    rw [mul_one_div,le_div_iff (by positivity)]
    linarith
  have q : radius N^d*(1+d*(1/(2*(N:ℝ)))) ≤ 1 :=
    bernLower _ (by positivity) (by unfold radius at r; linarith) _
  have x : radius N^d*(1+δ/2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add_left b 1) (pow_nonneg r.le d)).trans q
  have k : δ/3 ≤ 1-radius N^d := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+δ/2)
    nlinarith
  have o : 1/2 ≤ radius N^m := a.trans (pow_le_pow_of_le_one r.le u.le hm)
  rw [pow_add]
  linarith only [mul_le_mul o k (by positivity) (pow_nonneg r.le m)]

theorem peak_far (N n : ℕ) (hN : 1≤N) (δ : ℝ) (hd : 0<δ) (h1 : δ ≤ 1)
    (far : δ*N ≤ |(n:ℝ)-N|) : δ/6 ≤ |radius N^N-radius N^n| := by
  rcases le_total N n with hn|hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)] at far
    exact (gap N N d δ hN hd h1 le_rfl far).trans (le_abs_self _)
  · have a : δ * (N:ℝ) ≤ (↑(N-n) : ℝ) := by
      rw [Nat.cast_sub hn]
      rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn))] at far
    have b := gap N n (N-n) δ hN hd h1 hn a
    rw [Nat.add_sub_of_le hn] at b
    rw [abs_sub_comm]
    exact b.trans (le_abs_self _)

#print axioms radius_bounds
#print axioms bump_bounds
#print axioms bernLower
#print axioms peak_close
#print axioms gap
#print axioms peak_far
end
end Boundary214
