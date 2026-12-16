import Physical203

namespace Quenched203
open Average203 Ferro198 Lock203 Translate203 Physical203 Finset
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddGroup I]
  [Fintype V] [DecidableEq V]

theorem lower_tanh (k : ℝ) (p : 1/16≤k) : (Real.tanh k)⁻¹ ≤ 17 := by
  rw [←one_div,div_le_iff (tanh_positive (by linarith : 0<k)),Real.tanh_eq_sinh_div_cosh,
      ←mul_div_assoc,le_div_iff (Real.cosh_pos _),Real.sinh_eq,Real.cosh_eq]
  have a : 9/8≤Real.exp (k+k) := by linarith [Real.add_one_le_exp (k+k)]
  have b := mul_le_mul_of_nonneg_right a (Real.exp_pos (-k)).le
  rw [←Real.exp_add,show k+k+ -k=k by ring] at b
  linarith

variable (P : Finset I → Edge I → Source V) (a : Finset I → Source V)
def spin (k : ℝ) (b : Finset I) := mean (base univ (P b) k) (a b)

/-- P b and a b are the edge endpoints and the source on the quotient by
the equalities already imposed at b. Unused sites can be isolated spins.
The identification with a newly contracted graph is explicit in ins. -/
theorem quenched (S : List I) (hs : S.Nodup) (L : List (Edge I)) (m : ℕ) (hm : L.length≤m)
    (K D u : ℝ) (hu : 0<u) (hu' : u≤1/2) (hd : 2*cost m≤D)
    (temp : 1/16≤K-D*u)
    (ins : ∀ v ∈ Set.Icc 0 u,∀ i ∈ S,∀ b,spin P a (K-D*v) (insert i b) =
      mean (lock (base univ (P b) (K-D*v)) ((L.map (move i)).map (P b))) (a b)) :
    avg S u (spin P a (K-D*u)) ∅ ≤ spin P a K ∅ := by
  let f := fun v => spin P a (K-D*v)
  let r := fun v i b => f v (insert i b)-f v b
  let H := fun v b e => cov (base univ (P b) (K-D*v)) (a b) (P b e)
  let g := fun v b => ∑ e,H v b e
  have hp (v : ℝ) (hv : v ∈ Set.Icc 0 u) : 1/16≤K-D*v := by
    have nn : 0≤D := by linarith [cost_nonneg m]
    linarith only [temp,mul_le_mul_of_nonneg_left hv.2 nn]
  have nn (v : ℝ) (hv : v ∈ Set.Icc 0 u) (b) (e) : 0≤H v b e := by
    obtain ⟨h,l⟩ := tanh_bounds (by linarith [hp v hv] : 0≤K-D*v)
    exact gks (ferro_grows Ferro.init (add_all _ _ _ _ h l)) _ _
  have step (v : ℝ) (hv : v ∈ Set.Icc 0 u) (i) (hi : i ∈ S) (b) :
      0≤r v i b ∧ r v i b≤price (Real.tanh (K-D*v)) (H v b) (L.map (move i)) := by
    dsimp only [r,f]
    rw [ins v hv i hi b]
    exact move_gain (P b) _ (by linarith [hp v hv]) (a b) L i
  have der (v : ℝ) (_hv : v ∈ Set.Icc 0 u) (b) :
      HasDerivAt (fun x => f x b) (-D*g v b) v :=
    physical_shift univ (P b) (a b) K D v
  have paid (v : ℝ) (hv : v ∈ Set.Icc 0 u) (b) : total S (r v) b ≤ cost m*g v b :=
    bill S hs _ b L m hm _ (tanh_positive (by linarith [hp v hv] : 0<K-D*v))
      (lower_tanh _ (hp v hv)) (H v b) (nn v hv b) (fun i hi => (step v hv i hi b).2)
  have fin := comparison S u D (cost m) hu hu' (cost_nonneg _) hd f g r der
    (fun v hv b => sum_nonneg fun e _ => nn v hv b e)
    (fun v hv i hi b => (step v hv i hi b).1) (fun _ _ _ _ _ => le_rfl) paid
  simpa only [f,mul_zero,sub_zero] using fin

theorem avg_gsum (S : List I) (u : ℝ) (s : Finset I)
    (L : List (Source V)) (f : Finset I → Test V) :
    avg S u (fun b => gsum L (f b)) s =
      gsum L (fun q => avg S u (fun b => f b q) s) := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    simp only [gsum]
    rw [ih (fun b q => f b q+f b (q+a))]
    simp_rw [avg_add]

theorem all_equal (S : List I) (u : ℝ) (L : List (Source V))
    (f : Finset I → Test V) (g : Test V)
    (h : ∀ q,avg S u (fun b => f b q) ∅ ≤ g q) :
    avg S u (fun b => (2^(L.length):ℝ)⁻¹*gsum L (f b)) ∅ ≤
      (2^(L.length):ℝ)⁻¹*gsum L g := by
  rw [avg_scale,avg_gsum]
  exact mul_le_mul_of_nonneg_left (gsum_mono L h) (by positivity)

#print axioms lower_tanh
#print axioms quenched
#print axioms avg_gsum
#print axioms all_equal
end
end Quenched203
