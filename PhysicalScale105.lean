import Reindex105
import TransferLimit104
namespace PhysicalScale105
open CoreGeometry105 (level)
open CoreBox105 PathSqueeze105
open Sparse57 (Point)
open Incident102 (tip)
open Filter BigOperators
noncomputable section

def box (D : Finset Point) (d : ℕ) (K : ℝ) : ℝ :=
  if h : footprint d⊆D then
    let f := retract D ⟨level 0 0,h (by simp [footprint])⟩
    let E := induced D
    GraphSources105.gibbs E (fun e => f e.1) (fun e => f (tip e)) K
      (GraphSources105.ends (f (level 0 0)) (f (level d 0))) /
      GraphSources105.gibbs E (fun e => f e.1) (fun e => f (tip e)) K (fun _ => 0)
  else 0

def upper (d : ℕ) (u : ℝ) := CoreLimit105.core (d+1) u + repeated (d+1) u +
    whole (d+1) u*(back (d+1) u/(1-back (d+1) u))

theorem finite (d : ℕ) (K : ℝ) (D : Finset Point) (inc : footprint d⊆D)
    (hu : 0<Real.tanh K) (tiny : 4*Real.tanh K<1) (small : back (d+1) (Real.tanh K)<1) :
    CoreLimit105.core (d+1) (Real.tanh K)/retain (d+1) (Real.tanh K) ≤ box D d K/(Real.tanh K)^d ∧
    box D d K/(Real.tanh K)^d ≤ upper d (Real.tanh K) := by
  let x : D := ⟨level 0 0,inc (by simp [footprint])⟩
  let y : D := ⟨level d 0,inc (by simp [footprint])⟩
  let f := retract D x
  have px : f (level 0 0)=x := Subtype.ext (inside x x.property)
  have py : f (level d 0)=y := Subtype.ext (inside x y.property)
  have lo := in_box d D inc K hu.le (by linarith)
  have hi := (WalkWords105.gibbs_bound D x y K hu.le).trans (Reindex105.upper d _ _ hu.le tiny small)
  rw [box,dif_pos inc]
  constructor
  · apply (le_div_iff (pow_pos hu d)).2
    rw [div_mul_eq_mul_div, mul_comm (CoreLimit105.core _ _)]
    exact lo
  · apply (div_le_iff (pow_pos hu d)).2
    change GraphSources105.gibbs _ _ _ _ (GraphSources105.ends (f (level 0 0)) (f (level d 0)))/_≤_
    rw [px,py]
    simpa only [upper,mul_comm] using hi

def BoxLimit (d : ℕ) (K C : ℝ) := Tendsto (fun D => box D d K) atTop (nhds C)

theorem limit (d : ℕ) (K C : ℝ) (hc : BoxLimit d K C)
    (hu : 0<Real.tanh K) (tiny : 4*Real.tanh K<1) (small : back (d+1) (Real.tanh K)<1) :
    CoreLimit105.core (d+1) (Real.tanh K)/retain (d+1) (Real.tanh K) ≤ C/(Real.tanh K)^d ∧
    C/(Real.tanh K)^d ≤ upper d (Real.tanh K) := by
  have cv := hc.div_const ((Real.tanh K)^d)
  have ev := eventually_ge_atTop (footprint d)
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds cv
    filter_upwards [ev] with D h using (finite d K D h hu tiny small).1
  · apply le_of_tendsto_of_tendsto cv tendsto_const_nhds
    filter_upwards [ev] with D h using (finite d K D h hu tiny small).2

theorem scaling {A : Type*} (l : Filter A) (d : A → ℕ) (K C : A → ℝ) (s S : ℝ)
    (hN : Tendsto (fun z => d z+1) l atTop) (hu : Tendsto (fun z => Real.tanh (K z)) l (nhds 0))
    (hNu : Tendsto (fun z => ((d z+1:ℕ):ℝ)*Real.tanh (K z)) l (nhds s))
    (bounds : ∀ᶠ z in l,0<Real.tanh (K z) ∧ ((d z+1:ℕ):ℝ)*Real.tanh (K z)≤S)
    (hc : ∀ᶠ z in l,BoxLimit (d z) (K z) (C z)) :
    Tendsto (fun z => C z/(Real.tanh (K z))^(d z)) l (nhds (RealGram104.value s)) := by
  apply PathSqueeze105.squeeze l (fun z => d z+1) _ _ s S hN hu hNu
    (bounds.mono (fun z h => ⟨h.1.le,h.2⟩))
  have sm := (hu.const_mul (8*(S+1))).eventually (gt_mem_nhds (by simp : 8*(S+1)*(0:ℝ)<1))
  filter_upwards [bounds,hc,sm,hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))] with z b c small t
  exact limit _ _ _ c b.1 (by linarith) ((back_bound _ _ _ b.1.le t.le b.2).2.trans_lt small)

theorem hidden {A : Type*} (l : Filter A) (m : ℕ) (n : A → ℕ) (K : A → ℝ) (C : A → ℕ → ℝ)
    (hn : Tendsto n l atTop) (hu : Tendsto (fun z => Real.tanh (K z)) l (nhds 0))
    (hs : Tendsto (fun z => (n z:ℝ)*Real.tanh (K z)) l (nhds 1))
    (pos : ∀ᶠ z in l,0<Real.tanh (K z))
    (physical : ∀ᶠ z in l,∀ d,BoxLimit d (K z) (C z d)) :
    ∀ᶠ z in l,¬ ∃ (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ),
      ∀ d,C z d=TransferLimit104.propagate m T a b d := by
  apply TransferLimit104.exclude l m (fun z => Real.tanh (K z)) C n (fun i => (i:ℝ)+1)
    (fun _ => by positivity) (fun i j hij => by apply add_lt_add_right; exact_mod_cast hij)
  intro i j
  let k := fun z => n z*(i.val+1)+n z*(j.val+1)
  let s : ℝ := ((i.val:ℝ)+1)+((j.val:ℝ)+1)
  have ht : Tendsto (fun z => k z+1) l atTop := by
    apply tendsto_atTop_mono (f:=n) _ hn
    intro z
    dsimp [k]
    nlinarith only [Nat.mul_le_mul_left (n z) (show 1≤i.val+1 by omega),Nat.zero_le (n z*(j.val+1))]
  have cv : Tendsto (fun z => ((k z+1:ℕ):ℝ)*Real.tanh (K z)) l (nhds s) := by
    convert (hs.mul_const s).add hu using 1
    · funext z; dsimp [k,s]; push_cast; ring
    · ring
  apply scaling l k K (fun z => C z (k z)) s (s+1) ht hu cv
  · filter_upwards [pos,cv.eventually (gt_mem_nhds (show s<s+1 by linarith))] with z p h using ⟨p,h.le⟩
  · exact physical.mono (fun z h => h (k z))

end
end PhysicalScale105



