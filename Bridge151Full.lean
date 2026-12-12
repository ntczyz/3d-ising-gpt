import Bridge151Extend
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Budget151 Real Words151
noncomputable section
namespace Bridge151.Square
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem average_error {S : Finset (Track I)} {p f g : Track I → ℝ} {a b : ℝ}
    (nn : ∀ w, 0 ≤ p w) (mass : (∑ w ∈ S, p w) = 1)
    (h : ∀ w ∈ S, |f w - g w| ≤ a * duration w + b) :
    |avg S p f - avg S p g| ≤ a * avg S p duration + b := by
  unfold avg
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have k (w : Track I) (hw : w ∈ S) :
      |p w*f w-p w*g w| ≤ a*(p w*duration w)+b*p w := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (nn w),mul_left_comm a,mul_comm b,←mul_add]
    exact mul_le_mul_of_nonneg_left (h _ hw) (nn _)
  refine (sum_le_sum k).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,mass,mul_one]

theorem scale_error {X Y L W k r B : ℝ} (hw : 0<W) (hk : 0<k) (hr : 0≤r)
    (time : k≤L) (err : |X-Y| ≤ 4*r*W*L + 2*r*W^2)
    (bound : |Y/(W^2*L)| ≤ B/W) :
    |X/(W^2*L)| ≤ (B+4*r)/W + 2*r/k := by
  have hl : 0<L := hk.trans_le time
  have d : 0<W^2*L := by positivity
  have ratio : |(X-Y)/(W^2*L)| ≤ 4*r/W + 2*r/L := by
    rw [abs_div,abs_of_pos d]
    exact le_trans (div_le_div_of_nonneg_right err d.le) (le_of_eq (by field_simp; ring))
  have b := abs_add ((X-Y)/(W^2*L)) (Y/(W^2*L))
  rw [←add_div,sub_add_cancel] at b
  have cmp := div_le_div_of_nonneg_left (show 0≤2*r by positivity) hk time
  rw [add_div B]
  linarith

variable {W : ℕ}
def fullAverage (l : List (Plane W)) (k : ℕ) (A : Mat (Plane W))
    (z : ℝ) (f : Whole W) :=
  let S := pack plus (words 2 l) (k+1)
  let p := wt A z
  avg S p (entire f) / ((W:ℝ)^2 * avg S p duration)

theorem full_square (K t : ℝ) (hk : 0≤K) (ht : 0<t) (lt : t<1)
    (hc : compatible (exp K) t) (W r : ℕ) (hw : 1≤W) (hr : 1≤r)
    (l : List (Plane W)) (all : ∀ i, i∈l) (nd : l.Nodup) :
    ∃ z, IsRoot (T t (exp K) (edges W)) l 2 z ∧
      (∀ w, IsRoot (T t (exp K) (edges W)) l 2 w → w=z) ∧
    ∀ (k : ℕ) (g : Test (Plane W)) (f : Whole W),
      (∀ m, Local pos r (core W r m) (g m)) →
      (∀ m x, ∀ i ∈ core W r m, |g m x i|≤1) →
      Complete K t ht lt r g f →
      |fullAverage l k (T t (exp K) (edges W)) z f| ≤
        (1+((r+1:ℕ):ℝ)^3 * log (2 * (1 + exp (12*K))) + 4*r)/W + 2*(r:ℝ)/(k+1) := by
  obtain ⟨z,root,uniq,h⟩ := local_square K t hk ht lt hc W r hw hr l all nd
  refine ⟨z,root,uniq,?_⟩
  intro k g f loc hg comp
  let A := T t (exp K) (edges W)
  let S := pack plus (words 2 l) (k+1)
  let p := wt A z
  have mass : (∑ w ∈ S, p w) = 1 := exact_mass A 2 l root (k+1)
  have pos : Positive A := fun x y => (entry_pos _ _ ht lt (one_le_exp_iff.mpr hk) _ x y).le
  have nn : ∀ w, 0≤p w := fun w => mul_nonneg (pow_nonneg root.1.le _) (path_nn pos _ w)
  have time : (k:ℝ)+1 ≤ avg S p duration := by
    have u (w : Track (Plane W)) (hw : w ∈ S) : (k:ℝ)+1 ≤ duration w := by
      unfold duration
      exact_mod_cast (pack_bound 2 l (k+1) w hw).1
    have v := sum_le_sum (s:=S) (fun w hw => mul_le_mul_of_nonneg_left (u w hw) (nn w))
    rw [←sum_mul,mass,one_mul] at v
    exact v
  have len (w : Track (Plane W)) (hw : w ∈ S) : 1≤w.length :=
    le_trans (Nat.succ_pos _) (pack_bound 2 l (k+1) w hw).1
  have err := average_error nn mass (fun w hw => extension hr comp w (len w hw))
  have pw : (0:ℝ)<W := by exact_mod_cast (show 0<W by omega)
  exact scale_error pw (by positivity) (by positivity) time err (h k (core W r) g loc hg)

#print axioms average_error
#print axioms scale_error
#print axioms full_square
end Bridge151.Square
