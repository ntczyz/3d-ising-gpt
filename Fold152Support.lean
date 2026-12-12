import Fold152GKS
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I E : Type*} [DecidableEq I] [DecidableEq E]
local notation "S" => Finset I

structure Factor (W : S → ℝ) extends Ferro W : Prop where
  surplus : Cone (fun x => W x-1)

theorem Factor.unit : Factor (fun _ : S => (1 : ℝ)) := by
  refine ⟨⟨fun _ => one_pos,Cone.atom unit_char,?_⟩,?_⟩
  · intro p; simp; exact Cone.atom unit_char
  simp; exact Cone.const 0 (le_refl _)

theorem Factor.mul {f g : S → ℝ} (hf : Factor f) (hg : Factor g) :
    Factor (fun x => f x*g x) := by
  refine ⟨⟨fun x => mul_pos (hf.pos x) (hg.pos x),hf.plain.mul hg.plain,?_⟩,?_⟩
  · intro p
    convert (hf.twice p).mul (hg.twice p) using 1
    funext x
    ring
  convert (hf.surplus.mul hg.plain).add hg.surplus using 1
  funext x
  ring

def bond (J : ℝ) (f : S → ℝ) (x : S) := Real.exp (J*f x)

theorem bond_surplus {J : ℝ} {f : S → ℝ} (hJ : 0≤J) (hf : Character f) :
    Cone (fun x => bond J f x-1) := by
  have up : 1≤Real.exp J := Real.one_le_exp hJ
  have down : Real.exp (-J)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hJ)
  have p : 0≤(Real.exp J+Real.exp (-J))/2-1 := by
    linarith only [Real.add_one_le_exp J,Real.add_one_le_exp (-J)]
  have m : 0≤(Real.exp J-Real.exp (-J))/2 := by linarith
  convert (Cone.const _ p).add (Cone.scale _ m (Cone.atom hf)) using 1
  funext x
  rcases hf.sign x with e|e <;> simp [bond,e] <;> ring

theorem bond_plain {J : ℝ} {f : S → ℝ} (hJ : 0≤J) (hf : Character f) :
    Cone (bond J f) := by
  simpa using (bond_surplus hJ hf).add (Cone.atom unit_char)

theorem bond_factor {J : ℝ} {f : S → ℝ} (hJ : 0≤J) (hf : Character f) :
    Factor (bond J f) := by
  refine ⟨⟨fun x => Real.exp_pos _,bond_plain hJ hf,?_⟩,bond_surplus hJ hf⟩
  intro p
  rcases hf.sign p with e|e
  · simp only [bond,hf.mult,e,one_mul]
    exact (bond_plain hJ hf).mul (bond_plain hJ hf)
  simp only [bond,hf.mult,e,neg_one_mul,mul_neg,←Real.exp_add,add_neg_self,Real.exp_zero]
  exact Cone.atom unit_char

def block (w : E → S → ℝ) (A : Finset E) (x : S) := ∏ e∈A,w e x

theorem block_factor {w : E → S → ℝ} (hw : ∀ e, Factor (w e)) (A : Finset E) :
    Factor (block w A) := by
  induction A using Finset.induction_on with
  | empty => simpa [block] using (Factor.unit (I:=I))
  | @insert e A he ih =>
    rw [show block w (insert e A) = (fun x => w e x*block w A x) by funext x; simp [block,he]]
    exact (hw e).mul ih

theorem block_split (w : E → S → ℝ) {A B : Finset E} (h : A ⊆ B) :
    block w B = fun x => block w A x * block w (B\A) x := by
  funext x
  rw [mul_comm]
  exact (prod_sdiff h).symm

variable [Fintype I]

theorem Ferro.zinc {f g : S → ℝ} (hf : Ferro f) (hg : Factor g) :
    Z f≤Z (fun x => f x*g x) := by
  have h := hf.first hg.surplus
  simpa [moment,mul_sub,sum_sub_distrib,Z] using h

theorem Ferro.minc {f g a : S → ℝ} (hf : Ferro f) (hg : Factor g) (ha : Cone a) :
    mean f a ≤ mean (fun x => f x*g x) a := by
  unfold mean
  rw [div_le_div_iff (Zpos hf.pos) (Zpos (fun x => mul_pos (hf.pos x) (hg.pos x)))]
  simpa only [moment,Z,mul_assoc,mul_comm (a _)] using hf.second ha hg.plain

theorem block_mono {w : E → S → ℝ} (hw : ∀ e, Factor (w e)) {A B : Finset E} (h : A ⊆ B) :
    Z (block w A)≤Z (block w B) := by
  rw [block_split w h]
  exact (block_factor hw A).toFerro.zinc (block_factor hw _)

theorem block_lat {w : E → S → ℝ} (hw : ∀ e, Factor (w e)) (A B : Finset E) :
    Z (block w A)*Z (block w B) ≤ Z (block w (A∪B))*Z (block w (A∩B)) := by
  have a : A∩B ⊆ A := inter_subset_left ..
  have b : A∩B ⊆ B := inter_subset_right ..
  have e : (A∪B)\A=B\(A∩B) := by ext; simp; tauto
  rw [block_split w (subset_union_left A B),e,block_split w a,block_split w b]
  have p := (block_factor hw (A∩B)).toFerro.second
    (block_factor hw (A\(A∩B))).plain (block_factor hw (B\(A∩B))).plain
  simpa only [moment,Z,mul_assoc] using p

variable [Fintype E]

def enabled (T : E → S) (P : S) := univ.filter (fun e => T e ⊆ P)

theorem enabled_mono (T : E → S) : Monotone (enabled T) := by
  intro P Q h e he
  simp [enabled] at he ⊢
  exact he.trans h

def onSet (w : E → S → ℝ) (T : E → S) (P : S) := block w (enabled T P)

theorem onSet_lat {w : E → S → ℝ} (hw : ∀ e, Factor (w e)) (T : E → S) :
    Lattice (fun P => Z (onSet w T P)) := by
  intro P Q
  have e : enabled T (P∩Q) = enabled T P ∩ enabled T Q := by
    ext i; simp [enabled,subset_inter_iff]
  have u : enabled T P ∪ enabled T Q ⊆ enabled T (P∪Q) :=
    union_subset (enabled_mono T (subset_union_left ..)) (enabled_mono T (subset_union_right ..))
  dsimp only [onSet]
  rw [e]
  exact le_trans (block_lat hw _ _) (mul_le_mul_of_nonneg_right (block_mono hw u)
    (Zpos (block_factor hw _).pos).le)

theorem onSet_inc {w : E → S → ℝ} (hw : ∀ e, Factor (w e)) (T : E → S) {f : S → ℝ}
    (hf : Cone f) : Monotone (fun P => mean (onSet w T P) f) := by
  intro P Q h
  dsimp only [onSet]
  rw [block_split w (enabled_mono T h)]
  exact (block_factor hw _).toFerro.minc (block_factor hw _) hf

theorem color_lat {v w : E → S → ℝ} (hv : ∀ e, Factor (v e)) (hw : ∀ e, Factor (w e))
    (T : E → S) :
    Lattice (fun P => Z (onSet v T P)*Z (onSet w T Pᶜ)) := by
  intro P Q
  have p := onSet_lat hv T P Q
  have q := onSet_lat hw T Pᶜ Qᶜ
  have ap (P : S) := Zpos (block_factor hv (enabled T P)).pos
  have bp (P : S) := Zpos (block_factor hw (enabled T P)).pos
  dsimp only
  rw [compl_union,compl_inter]
  have c := mul_le_mul p q (mul_nonneg (bp _).le (bp _).le) (mul_nonneg (ap _).le (ap _).le)
  linarith only [c]

#print axioms bond_factor
#print axioms block_lat
#print axioms onSet_inc
#print axioms color_lat
end Fold152
