import Marked175Edge
open Gate165 Grid165 Coarse169 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Marked175
variable {m n p : ℕ}
abbrev Labels (m n p : ℕ) := Finset (State (Box m n p))
def reps (m n p : ℕ) := classes A (B (torus m n p))
def label (s : Labels m n p) := rep A (B (torus m n p)) s

def wgt (K : Couplings (Cells m n p)) (u : State (Cells m n p)) :=
  xyz (coarse (torus m n p) K u)

theorem wgt_pos (K : Couplings (Cells m n p)) (u : State (Cells m n p)) : 0 < wgt K u := by
  have g (i : Axis) : 0 < coarse (torus m n p) K u i :=
    prod_pos (fun _ _ => Real.exp_pos _)
  exact mul_pos (mul_pos (g _) (g _)) (g _)

theorem zpos (m n p : ℕ) (K : Couplings (Cells m n p)) : 0 < perZ m n p K :=
  sum_pos (fun u _ => wgt_pos K u) ⟨nilState _,mem_univ _⟩

def mean (K : Couplings (Cells m n p)) (F : State (Cells m n p) → ℝ) :=
  (∑ u,wgt K u * F u)/perZ m n p K

variable (K : Couplings (Large m n p))

def raw (F : State (Box m n p) → ℝ) :=
  (∑ q,xyz (fine (torus m n p) (subK K) q)*F q) /
    perZ (twice m) (twice n) (twice p) K

def prob (s : Labels m n p) :=
  perZ m n p (splitK K s true) * perZ m n p (splitK K s false) /
   (2 * perZ (twice m) (twice n) (twice p) K)

def mix (V : Labels m n p → ℝ) := ∑ s ∈ reps m n p,prob K s * V s

theorem prob_pos (s : Labels m n p) : 0 < prob K s :=
  div_pos (mul_pos (zpos _ _ _ _) (zpos _ _ _ _)) (mul_pos (by norm_num) (zpos _ _ _ _))

theorem prob_one : mix K (fun _ => 1) = 1 := by
  simp only [mix,mul_one,prob,←sum_div]
  apply (div_eq_iff (mul_pos (by norm_num : (0:ℝ)<2) (zpos _ _ _ K)).ne').mpr
  rw [recursion K]
  unfold reps
  ring

theorem raw_large (x : State (Large m n p) → ℝ) :
    mean K x = raw K (fun q => x (q ∘ (axisScale m n p).symm)) := by
  let e : State (Large m n p) ≃ State (Box m n p) :=
    (axisScale m n p).symm.arrowCongr (Equiv.refl Bool)
  rw [mean,raw,←Equiv.sum_comp e]
  apply congrArg (fun z => z/perZ _ _ _ K)
  apply sum_congr rfl
  intro u _
  have eu : e u=u ∘ axisScale m n p := rfl
  have h : e u ∘ (axisScale m n p).symm=u := by rw [eu];funext i;simp
  rw [h,eu]
  simp only [wgt,xyz,axis_eq]

theorem condition (F : State (Box m n p) → ℝ)
    (V : State (Box m n p) → State (Cells m n p) → ℝ)
    (hV : ∀ q h,F (act A (B (torus m n p)) q h)=V q h.2) :
    raw K F=mix K (fun s => mean (splitK K s false) (V (label s))) := by
  let e := torus m n p
  let W := fun q => xyz (fine e (subK K) q) * F q
  have t := regroup A (B e) W
  dsimp only [e] at t
  rw [size_two,Nat.cast_ofNat] at t
  let Z := perZ (twice m) (twice n) (twice p) K
  have nz : 0 < Z := zpos _ _ _ _
  change (∑ q,W q)/Z=_
  rw [show (∑ q,W q)/Z=2*(∑ q,W q)/(2*Z) by field_simp;ring,t,sum_div,mix]
  refine sum_congr rfl (fun s _ => ?_)
  let zA := perZ m n p (splitK K s true)
  let zB := perZ m n p (splitK K s false)
  let y := ∑ u,wgt (splitK K s false) u * V (label s) u
  have eq : (∑ h,W (act A (B e) (label s) h))=zA*y := by
    rw [Fintype.sum_prod_type]
    dsimp only [W,zA,y,perZ,coarseZ]
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    dsimp only [e]
    rw [two_fields,hV,mul_assoc]
    rfl
  change (∑ h,W (act A (B e) (label s) h))/(2*Z)=zA*zB/(2*Z)*(y/zB)
  have nh : 0 < zB := zpos _ _ _ _
  rw [eq]
  field_simp
  ring

#print axioms prob_pos
#print axioms prob_one
#print axioms raw_large
#print axioms condition
end Marked175
