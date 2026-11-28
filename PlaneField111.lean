import GraphSources105
import Mathlib.Tactic.LinearCombination

namespace PlaneField111
open Finset
open scoped BigOperators

-- Division-free insertion of two arbitrary local fields in a symmetric plane.
theorem two_fields {S : Type*} [Fintype S] (w f g : S → ℝ) (c d e : ℝ)
    (odd₁ : (∑ s, w s*f s)=0) (odd₂ : (∑ s, w s*g s)=0) :
    (∑ s, w s*(c+d*f s)*(c+e*g s)) =
      c^2*(∑ s, w s)+d*e*(∑ s,w s*f s*g s) := by
  calc
    _ = ∑ s, (c^2*w s + (c*d)*(w s*f s) + (c*e)*(w s*g s) +
          (d*e)*(w s*f s*g s)) := by
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by simp only [sum_add_distrib,←mul_sum,odd₁,odd₂,mul_zero,add_zero]

-- Formula survives squaring the one-plane response and dividing out the
-- two isolated flip weights. No assumptions about the size of the plane.
theorem odds (base c d corr : ℝ) (hb : base≠0) (hc : c≠0) :
    ((base*(c^2+d^2*corr))^2*base^2)/(base*c)^4 =
      (1+(d/c)^2*corr)^2 := by field_simp; ring

-- Toggling a path adds at most its length to the number of occupied edges.
theorem toggle_weight (t : ℝ) (ht : 0≤t) (hle : t≤1) (new old len : ℕ)
    (size : new≤old+len) : t^old*t^len≤t^new := by
  rw [←pow_add]
  exact pow_le_pow_of_le_one ht hle size

-- Finite geometric tail measured at the deliberately conservative v=1/12.
-- A telescoping majorant avoids any unverified contour estimate library.
def major (k : ℕ) : ℚ := ((12*(k:ℚ)+4)/9)*(1/4:ℚ)^k
theorem tail_step (k : ℕ) :
    major k = (k:ℚ)*(1/4:ℚ)^k + major (k+1) := by
  unfold major
  push_cast
  rw [pow_succ]
  ring
theorem tail_start : major 4=13/576 := by norm_num [major]
theorem correlation_floor : (1:ℚ)-2*8*major 4=23/36 := by
  rw [tail_start]; norm_num

-- Sum the field weights of the freely chosen component signs.
theorem cluster_sum {I : Type*} [Fintype I] [DecidableEq I] (h : I → ℝ) :
    (∑ b : I → Bool, ∏ i, if b i then Real.exp (h i) else Real.exp (-h i)) =
      ∏ i, (2*Real.cosh (h i)) := by
  have e := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun i : I => fun b : Bool => if b then Real.exp (h i) else Real.exp (-h i))
  simp only [Fintype.piFinset_univ] at e
  rw [e]
  apply prod_congr rfl
  intro i _
  simp [Fintype.sum_bool, Real.cosh_eq]
  ring

-- If no factor jointly sees the two sites then each determinant vanishes;
-- that property is preserved by the product over all local factors.
theorem product_test {I : Type*} [Fintype I] (a b c d : I → ℝ)
    (h : ∀ i, a i*d i=b i*c i) :
    (∏ i,a i)*(∏ i,d i)=(∏ i,b i)*(∏ i,c i) := by
  simp only [←prod_mul_distrib,h]

theorem strict_contrast (r g : ℝ) (hr : 0<r) (hg : 0<g) : 1<(1+r^2*g)^2 := by
  have pos : 0<r^2*g := by positivity
  nlinarith [sq_nonneg (r^2*g)]

abbrev spin := Incident102.sign
noncomputable def plane {I V : Type*} [Fintype I] (u v : I → V) (K : ℝ)
    (s : V → Bool) := Real.exp (K*∑ e, spin (s (u e))*spin (s (v e)))

theorem reverse_spin (b : Bool) : spin (!b) = -spin b := by
  cases b <;> norm_num [spin, Incident102.sign]

theorem zero_mean {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] (u v : I → V)
    (K : ℝ) (i : V) : ∑ s, plane u v K s*spin (s i)=0 := by
  classical
  let flip : (V → Bool) ≃ (V → Bool) :=
    ⟨fun s i => !(s i),fun s i => !(s i),
      fun s => by funext i; simp,fun s => by funext i; simp⟩
  have inv (s : V → Bool) : plane u v K (flip s) = plane u v K s := by
    simp [plane,flip,reverse_spin]
  have e := Equiv.sum_comp flip (fun s => plane u v K s*spin (s i))
  simp only [inv] at e
  change (∑ s : V → Bool, plane u v K s*spin (!(s i))) = _ at e
  simp only [reverse_spin,mul_neg,sum_neg_distrib] at e
  linarith

theorem local_exp (x : ℝ) (b : Bool) :
    Real.exp (x*spin b) = Real.cosh x+Real.sinh x*spin b := by
  cases b <;> simp [spin,Incident102.sign,Real.cosh_eq,Real.sinh_eq] <;> ring

theorem physical_pair {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] (u v : I → V)
    (K h : ℝ) (i j : V) :
    (∑ s : V → Bool, plane u v K s * Real.exp (h*spin (s i)) *
      Real.exp (h*spin (s j))) =
      (Real.cosh h)^2*(∑ s, plane u v K s) +
      Real.sinh h*Real.sinh h*(∑ s, plane u v K s*spin (s i)*spin (s j)) := by
  simp only [local_exp]
  exact two_fields _ _ _ _ _ _ (zero_mean u v K i) (zero_mean u v K j)

-- In a sheet with one marked spin per row at most, changed marks cost
-- at least two cut edges each when a constant column supplies the sea sign.
theorem ground_bound (cut changed k : ℕ) (field sea best : ℤ)
    (sea_le : sea≤best) (best_pos : 0≤best) (cap : field≤k)
    (gain : field-sea≤2*changed) (split : k≤cut ∨ 2*changed≤cut) :
    -2*(cut:ℤ)+2*field≤2*best := by omega

-- Sum over the last two independently chosen boundary signs. The other
-- 2n-2 signs have sum 2j. Only a perfectly balanced remainder survives.
theorem kink (j : ℤ) :
    |2*j+2|-2*|2*j|+|2*j-2| = if j=0 then 4 else 0 := by
  rcases lt_trichotomy j 0 with h|h|h
  · rw [abs_of_nonpos (by omega : 2*j+2≤0),abs_of_nonpos (by omega : 2*j≤0),
        abs_of_nonpos (by omega : 2*j-2≤0),if_neg (by omega)]; omega
  · subst j; decide
  · rw [abs_of_nonneg (by omega : 0≤2*j+2),abs_of_nonneg (by omega : 0≤2*j),
        abs_of_nonneg (by omega : 0≤2*j-2),if_neg (by omega)]; omega

end PlaneField111
